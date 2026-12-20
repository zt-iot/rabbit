open Rabbit_interpreter
open Yojson.Basic.Util

let array key json =
  match member key json with
  | `Null -> []
  | value -> to_list value
;;

let field key json = to_string (member key json)

let nth what index xs =
  if index < 1 || index > List.length xs
  then failwith (Printf.sprintf "Invalid %s %d (available: %d)" what index (List.length xs));
  List.nth xs (index - 1)
;;

(* Tamarin names node ports #i:c0 and #j:p1. Include the intruder and
   auxiliary nodes in the ordering even when they have no Rabbit command. *)
let ordered graph =
  let clusters = array "jgClusters" graph in
  let collect key sub = array key graph @ List.concat_map (array sub) clusters in
  let nodes = collect "jgNodes" "jgcNodes" in
  let by_id = Hashtbl.create 32 in
  List.iter
    (fun n ->
       let id = field "jgnId" n in
       if Hashtbl.mem by_id id then failwith ("Duplicate node " ^ id);
       Hashtbl.add by_id id n)
    nodes;
  let parents = Hashtbl.create 32 in
  let endpoint key e = List.hd (String.split_on_char ':' (field key e)) in
  List.iter
    (fun e ->
       let src = endpoint "jgeSource" e in
       let dst = endpoint "jgeTarget" e in
       if not (Hashtbl.mem by_id src && Hashtbl.mem by_id dst)
       then failwith ("Missing trace node on " ^ src ^ " -> " ^ dst);
       Hashtbl.add parents dst src)
    (collect "jgEdges" "jgcEdges");
  let visited = Hashtbl.create 32 in
  let result = ref [] in
  let rec visit id =
    match Hashtbl.find_opt visited id with
    | Some true -> ()
    | Some false -> failwith ("Cyclic trace at " ^ id)
    | None ->
        Hashtbl.add visited id false;
        List.iter visit (Hashtbl.find_all parents id);
        Hashtbl.replace visited id true;
        let n = Hashtbl.find by_id id in
        (match member "jgnType" n with
         | `String "isIntruderRule" | `String "isFreshRule" -> ()
         | `String "unsolvedActionAtom" -> failwith ("Unsolved trace node " ^ id)
         | _ -> result := (id, field "jgnLabel" n, member "jgnMetadata" n) :: !result)
  in
  List.iter (fun n -> visit (field "jgnId" n)) nodes;
  List.rev !result
;;

let read file graph =
  let text = In_channel.with_open_text file In_channel.input_all |> String.trim in
  if String.starts_with ~prefix:"{" text
  then (
    let json = Yojson.Basic.from_string text in
    let graphs = if member "graphs" json = `Null then [ json ] else array "graphs" json in
    ordered (nth "graph" graph graphs))
  else (
    if graph <> 1 then failwith "Rule lists only contain one trace";
    String.split_on_char '\n' text
    |> List.mapi (fun i line -> string_of_int (i + 1), String.trim line, `Null)
    |> List.filter (fun (_, name, _) -> name <> "" && name.[0] <> '#'))
;;

let rule (e : Sem.edge) = Ident.to_string (e.id :> Ident.t)

let rec expand (e : Sem.edge) =
  match e.parts with
  | [] -> [ e ]
  | parts -> List.concat_map expand parts
;;

let edges (model : Sem.t) =
  List.concat_map
    (fun (_, group) ->
       match group with
       | Sem.Unbounded p -> p.edges
       | Bounded (_, ps) -> List.concat_map (fun (p : Sem.proc) -> p.edges) ps)
    model.proc_groups
;;

type t =
  { model : Sem.t
  ; raw : Sem.edge list
  ; optimized : Sem.edge list Lazy.t
  ; theory : Spthy.t Lazy.t
  }

let create model =
  (* Ident.local stamps rule names. Optimize exactly once, before the
     translation allocates any further identifiers. *)
  let compressed = lazy (Sem.optimize model) in
  { model
  ; raw = edges model
  ; optimized = lazy (edges (Lazy.force compressed))
  ; theory = lazy (Spthy.compile_sem (Lazy.force compressed))
  }
;;

let rules t =
  List.map (fun e -> rule e, List.map rule (expand e)) (Lazy.force t.optimized)
;;

let metadata key = function
  | `Null -> []
  | m -> array key m
;;

let fact_terms name facts =
  List.filter_map
    (fun f ->
       if field "jgnFactName" f = name then Some (array "jgnFactTerms" f) else None)
    facts
;;

(* State conclusions contain an optional parameter and counter, followed
   by the register and target variables in the order used by Spthy. *)
let matches_path model names meta path =
  let open Engine in
  let step = List.hd path in
  let p = List.find (fun p -> p.number = step.process.number) (processes step.after) in
  let rec matches (v : Typed.expr) term =
    let constant s = member "jgnConst" term = `String ("'" ^ s ^ "'") in
    let application f args =
      let xs = array "jgnParams" term in
      member "jgnFunct" term = `String f
      && List.length args = List.length xs
      && List.for_all2 matches args xs
    in
    match v.desc with
    | Unit -> constant "()"
    | Integer i -> constant (string_of_int i)
    | String s -> constant ("str:" ^ s)
    | Apply (id, args) -> application (Ident.to_string id) args
    | Tuple (a :: b :: rest) ->
        let tail = if rest = [] then b else { v with desc = Tuple (b :: rest) } in
        application "pair" [ a; tail ]
    | Ident { id; desc = Channel _; param = None } -> constant ("chan:" ^ Ident.to_string id)
    | Ident ({ desc = Channel _; param = Some value; _ } as c) ->
        application "pair" [ { v with desc = Ident { c with param = None } }; value ]
    | Ident { id; desc = ExtConst; _ } when String.starts_with ~prefix:"@" (fst id) ->
        member "jgnConst" term = `String (String.sub (fst id) 1 (String.length (fst id) - 1))
    | Ident { id; desc = ExtConst; _ } when not (String.starts_with ~prefix:"#" (fst id)) ->
        application (Ident.to_string id) []
    | Ident _ ->
        let key = match member "jgnConst" term with `String s -> s | _ -> "" in
        key <> "" && key.[0] <> '\''
        &&
        (match List.assoc_opt key !names with
         | Some known -> Typed.unify_expr known v = Some []
         | None when List.exists (fun (_, x) -> Typed.unify_expr x v = Some []) !names -> false
         | None ->
             names := (key, v) :: !names;
             true)
    | Boolean _ | Float _ | Tuple _ -> false
  in
  (* Compression can drop a guard binder before it reaches the State
     conclusion. Use premise and event payloads to distinguish such runs. *)
  let compatible facts (f : Sem.fact) =
    let check name args =
      match fact_terms (String.capitalize_ascii name) facts with
      | [ terms ] ->
          List.length terms = List.length args && List.for_all2 matches args terms
      | _ -> true
    in
    match f.desc with
    | Global (name, args) -> check name args
    | Channel { name; channel; args } -> check name (channel :: args)
    | _ -> true
  in
  let agrees s =
    let env = s.bindings @ s.process.locals in
    let premises = List.map (Terms.fact (Terms.eval model env)) s.edge.pre in
    List.for_all (compatible (metadata "jgnPrems" meta)) premises
    && List.for_all (compatible (metadata "jgnActs" meta)) s.events
  in
  let states =
    List.filter
      (fun f -> String.starts_with ~prefix:"State_" (field "jgnFactName" f))
      (metadata "jgnConcs" meta)
  in
  List.for_all agrees path
  && List.for_all
    (fun f ->
       let id = Ident.to_string (fst p.graph.pid :> Ident.t) in
       let expected = "State_" ^ id ^ "_" ^ Sem.Index.to_string' p.pc in
       let values = p.register :: List.map (fun x -> List.assoc x p.locals) step.edge.target_vars in
       let terms = array "jgnFactTerms" f in
       let skip = List.length terms - List.length values in
       field "jgnFactName" f = expected
       && skip >= 0
       && List.for_all2 matches values (List.filteri (fun i _ -> i >= skip) terms))
    states
;;

let rec input names term =
  let expr (desc : Typed.expr') = { Terms.unit with Typed.desc } in
  match member "jgnConst" term with
  | `String key ->
      (match List.assoc_opt key names with
       | Some v -> v
       | None ->
           let s = String.trim key in
           if String.length s >= 2 && s.[0] = '\'' && s.[String.length s - 1] = '\''
           then (
             let s = String.sub s 1 (String.length s - 2) in
             match int_of_string_opt s with
             | Some n -> expr (Integer n)
             | None when s = "()" -> Terms.unit
             | None when String.starts_with ~prefix:"str:" s ->
                 expr (String (String.sub s 4 (String.length s - 4)))
             | None -> expr (String s))
           else expr (Ident { id = Ident.global ("@" ^ s); desc = ExtConst; param = None }))
  | _ ->
      let f = field "jgnFunct" term in
      let args = List.map (input names) (array "jgnParams" term) in
      (match f, args with
       | "pair", _ -> expr (Tuple args)
       | _, [] -> expr (Ident { id = Ident.global f; desc = ExtConst; param = None })
       | _ -> expr (Apply (Ident.global f, args)))
;;

let reconstruct t nodes =
  let find name =
    let matches e = rule e = name in
    match List.find_opt matches t.raw with
    | None -> List.find_opt matches (Lazy.force t.optimized)
    | found -> found
  in
  let seen = ref [] in
  let steps = ref [] in
  let state = ref (Engine.initial t.model) in
  let names = ref [] in
  let apply id meta e =
    let pre = metadata "jgnPrems" meta in
    let inputs = List.concat_map (List.map (input !names)) (fact_terms "In" pre) in
    let start = Engine.with_inputs !state inputs in
    let rec paths state path = function
      | [] ->
          let mapping = ref !names in
          if matches_path t.model mapping meta path
          then [ path, !mapping ]
          else []
      | edge :: rest ->
          Engine.choices state
          |> List.concat_map (fun (s : Engine.step) ->
            if s.edge.id = edge.Sem.id then paths s.after (s :: path) rest else [])
    in
    match paths start [] (expand e) with
    | [ (path, mapping) ] ->
        names := mapping;
        state := (List.hd path).after;
        let injections =
          List.map
            (fun value ->
               { Typed.desc = Sem.Global ("K", [ value ])
               ; loc = Location.nowhere
               ; env = Env.empty ()
               })
            inputs
        in
        let path =
          match List.rev path with
          | [] -> assert false
          | first :: rest -> { first with events = injections @ first.events } :: rest
        in
        steps := List.rev_append path !steps
    | [] -> failwith (id ^ ": disabled rule or incompatible state for " ^ rule e)
    | _ -> failwith (id ^ ": ambiguous fact match for " ^ rule e)
  in
  List.iter
    (fun (id, name, meta) ->
       match find name with
       | Some e -> apply id meta e
       | None ->
           let theory = Lazy.force t.theory in
           let matches (r : Spthy.rule) = Ident.to_string r.id = name in
           if List.exists matches theory.proc_group_inits
           then (
             if List.mem name !seen then failwith ("Repeated process group " ^ name);
             seen := name :: !seen)
           else if not (List.exists matches (theory.constants @ theory.access_controls))
           then failwith (id ^ ": unknown Rabbit rule " ^ name))
    nodes;
  if !steps = [] then failwith "No Rabbit transitions in trace";
  List.rev !steps
;;

let load t file graph =
  try reconstruct t (read file graph) with
  | Type_error (message, _) | Yojson.Json_error message ->
      failwith ("Invalid Tamarin JSON: " ^ message)
;;
