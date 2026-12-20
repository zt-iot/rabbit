open Rabbit_interpreter
open Engine

let load path =
  let _, decls = Typer.load (Env.empty ()) path in
  initial (Sem.compile decls)
;;

let only state =
  match choices state with
  | [ step ] -> step
  | _ -> failwith "Expected exactly one transition"
;;

let check_guard () =
  let before = (only (load "guard.rab")).after in
  let selected = only before in
  assert (List.length (facts before) = 2);
  assert (List.map (fun (_, f) -> Sem.string_of_fact f) (facts selected.after) = [ "::A(1)" ]);
  let event = only selected.after in
  assert (List.map Sem.string_of_fact event.events = [ "::Chosen(2)" ])
;;

let examples = "../../examples/"

let run file =
  let rec loop fuel events state =
    if fuel = 0
    then events
    else (
      match choices state with
      | [] -> events
      | step :: _ ->
          loop (fuel - 1) (List.map Sem.string_of_fact step.events @ events) step.after)
  in
  loop 100 [] (load (examples ^ file))
;;

let () =
  check_guard ();
  let files = Sys.readdir examples in
  Array.iter
    (fun file ->
       if String.ends_with ~suffix:".rab" file && file.[0] >= '0' && file.[0] <= '9'
       then (
         let events = run file in
         match file with
         | "070_file.rab" | "092_nullary.rab" | "141_structure_fetch.rab" ->
             assert (List.mem "::Valid()" events)
         | "150_loop.rab" ->
             assert (events = [ "::Valid()"; "LoopOut(0.1)"; "LoopBack(0.1)"; "LoopIn(0.1)" ])
         | "020_pingpong.rab" -> assert (List.mem "::Valid(#1)" events)
         | _ -> ()))
    files
;;
