open Rabbit_interpreter

(** Per-model rule index, shared by repeated replays. *)
type t

(** Index both original and compressed rules. *)
val create : Sem.t -> t

(** Show the default Tamarin rule names and their Rabbit steps. *)
val rules : t -> (string * string list) list

(** [load model file graph] reconstructs a finite execution from a Tamarin
    JSON graph (one-based index) or ordered rule names. Raises [Failure]
    when the trace is malformed, ambiguous or inconsistent with the model. *)
val load : t -> string -> int -> Engine.step list
