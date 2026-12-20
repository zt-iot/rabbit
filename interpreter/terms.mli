(** Runtime values are Rabbit expressions with no free variables. *)

val unit : Typed.expr
(** Initial register value. *)

val fresh : int -> Typed.expr
(** [fresh n] names the private atom allocated at counter [n]. *)

val ground : Typed.expr -> bool
(** Check that all variables, parameters and register references are resolved. *)

val eval : Sem.t -> Typed.subst -> Typed.expr -> Typed.expr
(** Substitute bindings and expand constant definitions, leaving unmatched guard
    variables intact. Ground terms reduce innermost with the first matching
    left-to-right equation. Raises [Failure] on excessive rewriting or a rule
    with an unbound result variable. *)

val fact : (Typed.expr -> Typed.expr) -> Sem.fact -> Sem.fact
(** Map over the expressions of a fact, preserving its owner and location. *)
