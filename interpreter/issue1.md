# Preserve source locations and transition provenance in Sem.edge

The Rabbit debugger needs a source location for each transition to display
the current command and set line breakpoints. It also needs the ordered
sequence of original transitions behind each compressed Tamarin rule so
that users can step forward and backward through a replay.

Currently, `interpreter/locations.sed` adds this information to build-time
copies of `src/sem.ml` and `src/sem.mli`. The script matches source text,
so reformatting an edge constructor can break the interpreter build.

Could the compiler expose this information directly? One option is to add
two fields to `Sem.edge`:

```ocaml
; origin : Location.t
; parts : edge list
```

An ordinary edge would carry its source location and an empty list.
Compressing `e1` followed by `e2` would keep `e1.origin` and store
`[e1; e2]`. Recursive expansion would recover the original execution order.
Would a separate mapping keyed by edge ID be preferable?

The goal is to remove `interpreter/locations.sed` while keeping generated
Tamarin theories unchanged. Regression tests should check line breakpoints
and replay of both compressed and uncompressed rules.
