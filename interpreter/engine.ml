open Sem

type process =
  { number : int
  ; graph : Sem.proc
  ; pc : Index.t
  ; locals : Typed.subst
  ; register : Typed.expr
  }

type state =
  { model : Sem.t
  ; processes : process list
  ; facts : (int option * Sem.fact) list
  ; next : int
  }

type step =
  { process : process
  ; edge : edge
  ; events : Sem.fact list
  ; bindings : Typed.subst
  ; after : state
  }

let processes s = s.processes
let facts s = s.facts

let initial (model : Sem.t) =
  let next = ref 1 in
  let groups (_, group) =
    match group with
    | Unbounded p -> [ p, [] ]
    | Bounded (param, ps) ->
        let value = Terms.fresh !next in
        incr next;
        List.map (fun p -> p, [ (param :> Ident.t), value ]) ps
  in
  let processes =
    List.concat_map groups model.proc_groups
    |> List.mapi (fun i (graph, locals) ->
      { number = i + 1; graph; pc = Index.zero; locals; register = Terms.unit })
  in
  { model; processes; next = !next; facts = [] }
;;

let outgoing p = List.filter (fun e -> e.source = p.pc) p.graph.edges

let conditions s p =
  outgoing p
  |> List.map (fun e ->
    List.map (Terms.fact (Terms.eval s.model p.locals)) e.pre
    |> List.map string_of_fact
    |> String.concat ", ")
  |> String.concat " or "
;;

let owner p (f : Sem.fact) =
  match f.desc with
  | Channel _ | Global _ -> None
  | _ -> Some p.number
;;

let equal a b = Typed.unify_expr a b = Some []

let channel_allowed s p (channel : Typed.expr) syscall =
  let allowed ((arg : Typed.chan_arg), call) =
    call = syscall
    &&
    match channel.desc with
    | Ident { id; param; desc = Channel _ } when id = arg.channel ->
        (match arg.parameter, param with
         | None, None | Some None, Some _ -> true
         | Some (Some e), Some v -> equal (Terms.eval s.model p.locals e) v
         | _ -> false)
    | _ -> false
  in
  List.exists
    (fun (_, rules) ->
       List.exists (fun (id, grants) -> id = fst p.graph.pid && List.exists allowed grants) rules)
    s.model.access_controls
;;

(* Backtracking over individual occurrences preserves multiplicity. Neither
   a failed guard nor previewing the available choices consumes anything. *)
let select f xs =
  let rec loop left = function
    | [] -> []
    | x :: right ->
        let result = f x (List.rev_append left right) in
        result @ loop (x :: left) right
  in
  loop [] xs
;;

let transitions s p edge =
  let env bindings = bindings @ ((edge.update.rho, p.register) :: p.locals) in
  let eval bindings = Terms.eval s.model (env bindings) in
  let finish bindings facts next =
    let value = eval bindings in
    let update locals (id, change) =
      let rest = List.remove_assoc id locals in
      match change with
      | Update.Drop -> rest
      | New e | Update e -> (id, value e) :: rest
    in
    let locals = List.fold_left update p.locals edge.update.items in
    if not (List.for_all (fun (_, v) -> Terms.ground v) locals)
    then []
    else (
      let register = value edge.update.register in
      let moved = { p with pc = edge.target; locals; register } in
      let processes = List.filter (fun q -> q.number <> p.number) s.processes @ [ moved ] in
      let post = List.map (fun f -> owner p f, Terms.fact value f) edge.post in
      let after = { s with processes; facts = facts @ post; next } in
      let events = List.map (Terms.fact value) edge.tag in
      [ { process = p; edge; events; bindings; after } ])
  in
  let rec check bindings facts next = function
    | [] -> finish bindings facts next
    | f :: rest ->
        let test = Terms.fact (eval bindings) f in
        let continue more remaining = check (more @ bindings) remaining next rest in
        (match test.desc with
         | Fresh id -> check ((id, Terms.fresh next) :: bindings) facts (next + 1) rest
         | Eq (x, y) ->
             (match Typed.unify_expr x y with
              | Some more -> continue more facts
              | None -> [])
         | Neq (x, y) ->
             if Terms.ground x && Terms.ground y && not (equal x y)
             then continue [] facts
             else []
         | Access { channel; syscall; _ } when channel_allowed s p channel syscall ->
             continue [] facts
         | _ ->
             select
               (fun (pid, stored) remaining ->
                  if pid <> owner p test
                  then []
                  else (
                    match unify_fact test stored with
                    | None -> []
                    | Some more ->
                        (match test.desc with
                         | Access _ -> continue more facts
                         | _ -> continue more remaining)))
               facts)
  in
  (* Evaluate tests after the linear patterns have bound their variables. *)
  let priority (f : Sem.fact) =
    match f.desc with
    | Eq _ -> 1
    | Neq _ | Access _ -> 2
    | _ -> 0
  in
  let pre = List.stable_sort (fun a b -> compare (priority a) (priority b)) edge.pre in
  check [] s.facts s.next pre
;;

let choices s =
  List.concat_map
    (fun p ->
       outgoing p
       |> List.stable_sort (fun a b -> Bool.compare a.attack b.attack)
       |> List.concat_map (transitions s p))
    s.processes
;;

let with_inputs s values =
  let input v : Sem.fact =
    { Typed.desc = Global ("In", [ v ]); env = Env.empty (); loc = Location.nowhere }
  in
  { s with facts = s.facts @ List.map (fun v -> None, input v) values }
;;
