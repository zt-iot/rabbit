# Rabbit interpreter and debugger issues

## High priority

- [ ] **Validate Tamarin replay end to end.** The current tests use compiler
  output and hand-built JSON fixtures. Export a solved trace from Tamarin for
  the same Rabbit model with compression enabled and disabled. Replay both
  exports and check event order, local values and reverse stepping. Keep a
  small exported trace as a regression fixture.
- [ ] **Test individual transition rules.** Add focused tests for the rules
  in Section 5 of the journal paper. Check register updates, variable scope,
  fact consumption, access control, blocking and loop transitions. Verify
  that a failed guard leaves the state unchanged.

## Medium priority

- [ ] **Explore alternative branches and fact matches.** The random scheduler
  chooses a process, then takes its first enabled transition. Consider an
  option to randomize the second choice too. Test reproducibility with a
  fixed seed and preserve manual selection in the debugger.
- [ ] **Measure debugger history memory use.** Profile long runs and replays.
  If memory growth is excessive, evaluate a configurable history limit and
  explain how it would affect `back`.
- [ ] **Clarify the limits of equational reasoning.** Extend the existing
  documentation and tests with examples of directed rewriting, overlapping
  equations, the rewrite limit and guards that require reasoning beyond
  first-order matching.

## Low priority

- [ ] **Discuss a shared compiler library.** Ask the compiler maintainer
  whether Dune could expose the frontend and semantics as a library so the
  interpreter can stop copying compiler sources. The related
  [compiler metadata issue](#compiler-metadata-issue) covers source locations and
  the original steps behind compressed rules.
- [ ] **Make public documentation self-contained.** Remove references to
  the unpublished paper from public READMEs while retaining the explanation
  of graph indices. Keep research context in [the discussion log](interpreter/discussion.md).

## Deferred

Unbounded process generation is outside the current scope. The interpreter
instantiates each parameterized process group once.

## Compiler metadata issue

### Preserve source locations and transition provenance in Sem.edge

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
