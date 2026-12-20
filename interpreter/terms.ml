open Typed

let unit = { desc = Unit; env = Env.empty (); loc = Location.nowhere }

let fresh n =
  (* The lexer cannot produce this identifier. Its identity depends only on
     the allocation counter, so reversing a step also reverses allocation. *)
  let id = Ident.global ("#" ^ string_of_int n) in
  { unit with desc = Ident { id; desc = ExtConst; param = None } }
;;

let rec ground (e : expr) =
  match e.desc with
  | Ident { desc = Var | Param | Rho; _ } -> false
  | Ident { param; _ } -> Option.fold ~none:true ~some:ground param
  | Tuple xs | Apply (_, xs) -> List.for_all ground xs
  | Unit | Boolean _ | String _ | Integer _ | Float _ -> true
;;

let eval (model : Sem.t) bindings expr =
  let fuel = ref 1000 in
  let rec visit bindings (e : expr) =
    let value = visit bindings in
    match e.desc with
    | Ident { id; desc = Var | Param | Rho; _ } ->
        (match List.assoc_opt id bindings with
         | None -> e
         | Some v -> visit (List.remove_assoc id bindings) v)
    | Ident ({ id; desc = Const _; param } as c) ->
        let param = Option.map value param in
        (match List.assoc id model.constants, param with
         | Value v, None -> visit [] v
         | Value_with_param (p, v), Some arg -> visit [ p, arg ] v
         (* A fresh constant family has one rigid atom per argument. *)
         | Fresh, None | Fresh_with_param, Some _ -> { e with desc = Ident { c with param } }
         | _ -> failwith ("Invalid constant argument for " ^ Ident.to_string id))
    | Ident ({ param = Some p; _ } as c) ->
        { e with desc = Ident { c with param = Some (value p) } }
    | Tuple xs -> reduce { e with desc = Tuple (List.map value xs) }
    | Apply (f, xs) -> reduce { e with desc = Apply (f, List.map value xs) }
    | Ident _ | Unit | Boolean _ | String _ | Integer _ | Float _ -> reduce e
  and reduce e =
    (* Matching only ground subjects prevents an equation from choosing a
       value for an unbound variable in a guard. *)
    if model.signature.equations = [] || not (ground e)
    then e
    else (
      let matches (lhs, rhs) =
        Option.map (fun subst -> subst, rhs) (unify_expr lhs e)
      in
      match List.find_map matches model.signature.equations with
      | None -> e
      | Some (subst, rhs) ->
          if !fuel = 0 then failwith "Equation rewrite limit exceeded";
          decr fuel;
          let result = visit subst rhs in
          if not (ground result) then failwith "Unbound variable in equation result";
          result)
  in
  visit bindings expr
;;

let fact f (a : Sem.fact) =
  let desc : Sem.fact' =
    match a.desc with
    | Channel c -> Channel { c with channel = f c.channel; args = List.map f c.args }
    | Plain p -> Plain { p with args = List.map f p.args }
    | Eq (x, y) -> Eq (f x, f y)
    | Neq (x, y) -> Neq (f x, f y)
    | File p -> File { p with path = f p.path; contents = f p.contents }
    | Global (name, args) -> Global (name, List.map f args)
    | Structure s -> Structure { s with address = f s.address; args = List.map f s.args }
    | Access p -> Access { p with channel = f p.channel }
    | Fresh _ | Loop _ -> a.desc
  in
  { a with desc }
;;
