open Rabbit_interpreter

let arguments () =
  let limit = ref None in
  let seed = ref None in
  let round_robin = ref false in
  let file = ref None in
  let set_limit n =
    if n <= 0 then raise (Arg.Bad "--max-steps must be positive");
    limit := Some n
  in
  let set_file path =
    if Option.is_some !file then raise (Arg.Bad "Expected only one Rabbit model");
    file := Some path
  in
  let options =
    [ "--max-steps", Arg.Int set_limit, "N Stop after N transitions (default unlimited)"
    ; "--seed", Arg.Int (fun n -> seed := Some n), "N Reproduce a random process schedule"
    ; ( "--scheduler"
      , Arg.Symbol ([ "random"; "round-robin" ], fun s -> round_robin := s = "round-robin")
      , " Select the process scheduler (default random)" )
    ]
  in
  let usage = "Usage: rabbit-interpreter [OPTIONS] MODEL.rab" in
  Arg.parse options set_file usage;
  match !file, !round_robin, !seed with
  | Some path, false, None -> path, !limit, Some (Random.State.make_self_init ())
  | Some path, false, Some n -> path, !limit, Some (Random.State.make [| n |])
  | Some path, true, None -> path, !limit, None
  | Some _, true, Some _ ->
      prerr_endline "--seed and --scheduler=round-robin cannot be combined";
      exit 2
  | None, _, _ ->
      Arg.usage options usage;
      exit 2
;;

let finish state count =
  let blocked =
    Engine.processes state
    |> List.filter_map (fun p ->
      match Engine.outgoing p with
      | [] -> None
      | edge :: _ -> Some (p, edge.origin))
  in
  match blocked with
  | [] ->
      Printf.eprintf "Finished after %d steps.\n" count;
      0
  | _ ->
      Printf.eprintf "Blocked after %d steps.\n" count;
      List.iter
        (fun (p, loc) ->
           Format.eprintf
             "P%d at %t requires %s@."
             p.Engine.number
             (Location.print loc)
             (Engine.conditions state p))
        blocked;
      3
;;

(* Sample processes uniformly, so extra matching facts or branches do not
   increase a process's chance of being scheduled. Keep its first choice. *)
let schedule rng first rest =
  match rng, rest with
  | None, _ | _, [] -> first
  | Some random, _ ->
      let pid (s : Engine.step) = s.process.number in
      let steps = first :: rest in
      let runnable = List.sort_uniq Int.compare (List.map pid steps) in
      let selected = List.nth runnable (Random.State.int random (List.length runnable)) in
      List.find (fun s -> pid s = selected) steps
;;

let run model limit rng =
  let rec loop count state =
    match Engine.choices state with
    | [] -> finish state count
    | _ when limit = Some count ->
        Printf.eprintf "Step limit reached after %d steps.\n" count;
        4
    | first :: rest ->
        let step = schedule rng first rest in
        List.iter
          (fun event ->
             Printf.printf "P%d %s\n%!" step.process.number (Sem.string_of_fact event))
          step.events;
        loop (count + 1) step.after
  in
  loop 0 (Engine.initial model)
;;

let () =
  let path, limit, rng = arguments () in
  let error loc message =
    Format.eprintf "%t: %t@." (Location.print loc) message;
    exit 1
  in
  try
    let _, decls = Typer.load (Env.empty ()) path in
    exit (run (Sem.compile decls) limit rng)
  with
  | Ulexbuf.Error e -> error e.loc (Ulexbuf.print_error e.data)
  | Typer.Error e -> error e.loc (Typer.print_error e.data)
  | Sem.Error e -> error e.loc (Sem.print_error e.data)
  | Sys_error msg | Failure msg ->
      prerr_endline msg;
      exit 1
;;
