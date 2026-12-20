open Rabbit_interpreter
open Engine

type breakpoint =
  | Line of string option * int
  | Event of string
  | Stuck

type cursor =
  { state : state
  ; pending : step list option
  ; focus : int
  }

let say fmt = Printf.ksprintf print_endline fmt
let positive s =
  match int_of_string_opt s with
  | Some n when n > 0 -> n
  | _ -> failwith ("Expected a positive number, got " ^ s)
;;

let location = function
  | Location.Nowhere -> "?", 0
  | Location (p, _) -> p.pos_fname, p.pos_lnum
;;

let source e =
  let file, line = location e.Sem.origin in
  Printf.sprintf "%s:%d" file line
;;

let name p = fst (fst p.graph.pid :> Ident.t)
let label e = Ident.to_string (e.Sem.id :> Ident.t)

let bindings xs =
  xs
  |> List.map (fun (id, v) -> fst id ^ " = " ^ Typed.string_of_expr v)
  |> String.concat ", "
;;

let describe step =
  let values = bindings step.bindings in
  Printf.sprintf
    "P%d %s %s %s%s"
    step.process.number
    (name step.process)
    (source step.edge)
    (label step.edge)
    (if values = "" then "" else " [" ^ values ^ "]")
;;

let status state =
  let enabled = choices state in
  List.iter
    (fun p ->
       let info =
         match outgoing p with
         | [] -> "finished"
         | e :: _ ->
             let where = source e ^ " " ^ label e in
             if List.exists (fun s -> s.process.number = p.number) enabled
             then where
             else "stuck " ^ where ^ " requires " ^ conditions state p
       in
       say "P%d %s @%s %s" p.number (name p) (Sem.Index.to_string p.pc) info)
    (processes state)
;;

let event_name (f : Sem.fact) =
  match f.desc with
  | Global (n, _) | Plain { name = n; _ } | Channel { name = n; _ } -> n
  | Loop { mode; _ } -> "Loop" ^ Typed.string_of_loop_mode mode
  | _ -> Sem.string_of_fact f
;;

let parse_breakpoint = function
  | [ "stuck" ] -> Stuck
  | [ "event"; n ] ->
      Event (if String.starts_with ~prefix:"::" n then String.sub n 2 (String.length n - 2) else n)
  | [ "line"; s ] | [ s ] ->
      (match String.rindex_opt s ':' with
       | None -> Line (None, positive s)
       | Some i ->
           Line (Some (String.sub s 0 i), positive (String.sub s (i + 1) (String.length s - i - 1))))
  | _ -> failwith "Use break line [FILE:]N, break event NAME or break stuck"
;;

let line_hit e bp =
  let matches loc =
    let file, line = location loc in
    match bp with
    | Line (path, n) ->
        n = line
        && Option.fold ~none:true ~some:(fun f -> f = file || f = Filename.basename file) path
    | _ -> false
  in
  matches e.Sem.origin || List.exists (fun (f : Sem.fact) -> matches f.loc) e.pre
;;

let blocked state =
  let enabled = choices state in
  processes state
  |> List.filter_map (fun p ->
    if outgoing p = [] || List.exists (fun s -> s.process.number = p.number) enabled
    then None
    else Some p.number)
;;

let help =
  "choices | step [CHOICE] | continue [LIMIT] | back [COUNT] | restart\n\
   break line [FILE:]N | break event NAME | break stuck | breaks | clear [ID]\n\
   status | locals [PID] | print NAME [PID] | facts | trace | history\n\
   rules | replay FILE [GRAPH] | live | help | quit"
;;

let debug model =
  let replay = Replay.create model in
  let initial = { state = initial model; pending = None; focus = 1 } in
  let cursor = ref initial in
  let history = ref [] in
  let breaks = ref [] in
  let serial = ref 0 in
  let stopped = ref false in
  let check_current = ref true in
  let has f = List.exists (fun (_, bp, _) -> f bp) !breaks in
  let set c =
    cursor := c;
    stopped := false
  in
  let inspect pid =
    let id = match pid with [] -> !cursor.focus | [ s ] -> positive s | _ -> failwith "Use one PID" in
    match List.find_opt (fun p -> p.number = id) (processes !cursor.state) with
    | None -> failwith "Unknown process"
    | Some p -> p
  in
  let options () =
    match !cursor.pending with
    | None -> choices !cursor.state
    | Some [] -> []
    | Some (s :: _) -> [ s ]
  in
  let run single index limit =
    let report_stuck focus =
      cursor := { !cursor with focus };
      say "Stuck breakpoint at P%d" focus;
      status !cursor.state
    in
    let rec advance remaining =
      match options () with
      | [] ->
          if Option.is_some !cursor.pending
          then say "Replay complete"
          else say "No enabled transitions";
          status !cursor.state
      | available ->
          if index > List.length available then failwith "Unknown choice";
          let s = List.nth available (index - 1) in
          let stuck = has (( = ) Stuck) in
          let before = if stuck then blocked !cursor.state else [] in
          if not (single || !stopped) && has (line_hit s.edge)
          then (
            stopped := true;
            cursor := { !cursor with focus = s.process.number };
            say "Line breakpoint before %s" (describe s))
          else (
            let pending = Option.map List.tl !cursor.pending in
            history := (!cursor, s) :: !history;
            set { state = s.after; pending; focus = s.process.number };
            if single then say "%s" (describe s);
            List.iter (fun f -> say "P%d %s" s.process.number (Sem.string_of_fact f)) s.events;
            let hit = List.exists (fun f -> has (( = ) (Event (event_name f)))) s.events in
            let newly_stuck =
              if stuck
              then List.find_opt (fun n -> not (List.mem n before)) (blocked s.after)
              else None
            in
            if hit then say "Event breakpoint after %s" (describe s);
            Option.iter report_stuck newly_stuck;
            if not (single || hit || Option.is_some newly_stuck)
            then
              if remaining = 1 then say "Step limit reached" else advance (remaining - 1))
    in
    let check = !check_current && not single && has (( = ) Stuck) in
    check_current := false;
    match (if check then blocked !cursor.state else []) with
    | focus :: _ -> report_stuck focus
    | [] -> advance limit
  in
  let count default = function
    | [] -> default
    | [ s ] -> positive s
    | _ -> failwith "Expected at most one number"
  in
  let command = function
    | [] -> ()
    | [ "quit" ] | [ "q" ] -> raise Exit
    | [ "help" ] | [ "h" ] -> say "%s" help
    | [ "status" ] -> status !cursor.state
    | [ "rules" ] ->
        List.iter (fun (r, parts) -> say "%s -> %s" r (String.concat " " parts)) (Replay.rules replay)
    | [ "choices" ] -> List.iteri (fun i s -> say "%d. %s" (i + 1) (describe s)) (options ())
    | ("s" | "step") :: args -> run true (count 1 args) 1
    | ("c" | "continue") :: args -> run false 1 (count 10000 args)
    | ("b" | "back") :: args ->
        let n = count 1 args in
        if n > List.length !history then failwith "Cannot go back past the start";
        for _ = 1 to n do
          set (fst (List.hd !history));
          history := List.tl !history
        done;
        status !cursor.state
    | [ "restart" ] ->
        history := [];
        check_current := true;
        set initial;
        status initial.state
    | [ "live" ] ->
        set { !cursor with pending = None };
        status !cursor.state
    | "replay" :: file :: args ->
        let plan = Replay.load replay file (count 1 args) in
        history := [];
        check_current := true;
        set { initial with pending = Some plan };
        say "Replaying %d Rabbit steps" (List.length plan);
        run false 1 (List.length plan + 1)
    | "break" :: args ->
        let bp = parse_breakpoint args in
        if bp = Stuck then check_current := true;
        incr serial;
        breaks := (!serial, bp, String.concat " " args) :: !breaks;
        say "Breakpoint %d" !serial
    | [ "breaks" ] -> List.iter (fun (i, _, s) -> say "%d %s" i s) (List.rev !breaks)
    | [ "clear" ] -> breaks := []
    | [ "clear"; n ] ->
        let i = positive n in
        breaks := List.filter (fun (j, _, _) -> i <> j) !breaks
    | "locals" :: args ->
        let p = inspect args in
        say "P%d register = %s" p.number (Typed.string_of_expr p.register);
        List.iter (fun entry -> say "%s" (bindings [ entry ])) p.locals
    | "print" :: var :: args ->
        let p = inspect args in
        (match List.find_opt (fun ((v, _), _) -> v = var) p.locals with
         | Some entry -> say "%s" (bindings [ entry ])
         | None -> failwith ("No local named " ^ var))
    | [ "facts" ] ->
        List.iter
          (fun (owner, f) ->
             let scope = Option.fold ~none:"shared" ~some:(Printf.sprintf "P%d") owner in
             say "%s %s" scope (Sem.string_of_fact f))
          (facts !cursor.state)
    | [ "history" ] -> List.iter (fun (_, s) -> say "%s" (describe s)) (List.rev !history)
    | [ "trace" ] ->
        List.iter
          (fun (_, s) ->
             List.iter (fun f -> say "P%d %s" s.process.number (Sem.string_of_fact f)) s.events)
          (List.rev !history)
    | _ -> failwith "Unknown command. Type help"
  in
  status initial.state;
  try
    while true do
      if Unix.isatty Unix.stdin then Printf.printf "rabbit> %!";
      let line = read_line () in
      try command (Str.split (Str.regexp "[ \t]+") (String.trim line)) with
      | Sys_error msg | Failure msg -> say "Error: %s" msg
    done
  with
  | Exit | End_of_file -> ()
;;

let () =
  let error loc msg =
    Format.eprintf "%t: %t@." (Location.print loc) msg;
    exit 1
  in
  if Array.length Sys.argv <> 2 then (
    prerr_endline "Usage: debugger MODEL.rab";
    exit 2);
  try
    (* Rabbit links Sem_debug.E.default, which allocates one register before
       loading the model. Its stamp affects every emitted Tamarin rule name. *)
    ignore (Ident.local "rho");
    let _, decls = Typer.load (Env.empty ()) Sys.argv.(1) in
    debug (Sem.compile decls)
  with
  | Ulexbuf.Error e -> error e.loc (Ulexbuf.print_error e.data)
  | Typer.Error e -> error e.loc (Typer.print_error e.data)
  | Sem.Error e -> error e.loc (Sem.print_error e.data)
  | Sys_error msg | Failure msg ->
      prerr_endline msg;
      exit 1
;;
