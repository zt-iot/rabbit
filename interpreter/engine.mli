(** Persistent configurations of the finite Rabbit system. *)
type process =
  { number : int
  ; graph : Sem.proc
  ; pc : Sem.Index.t
  ; locals : Typed.subst
  ; register : Typed.expr
  }

type state

(** One enabled edge with a particular match of its preconditions. *)
type step =
  { process : process
  ; edge : Sem.edge
  ; events : Sem.fact list
  ; bindings : Typed.subst
  ; after : state
  }

(** Instantiate each group once, sharing its parameter. *)
val initial : Sem.t -> state

(** Processes in scheduling order. *)
val processes : state -> process list

(** Shared facts and process-owned facts with their owner number. *)
val facts : state -> (int option * Sem.fact) list

(** All outgoing edges, including blocked ones. *)
val outgoing : process -> Sem.edge list

(** Enumerate executable transitions in deterministic order. *)
val choices : state -> step list

(** Render the evaluated conditions at the current program point. *)
val conditions : state -> process -> string

(** Supply concrete In premises from a Tamarin witness. The witness is
    responsible for the derivation of the supplied terms. *)
val with_inputs : state -> Typed.expr list -> state
