# Rabbit interpreter

`rabbit-interpreter` runs one execution of a Rabbit model and prints its events.
You can run it without Tamarin. To verify lemmas across possible executions,
see [Running Rabbit and Tamarin](../README.md#running-rabbit-and-tamarin).

## Build

Run the commands below from the repository root. If you already have Rabbit's
dependencies in an active OCaml switch, skip to `dune build`. For a fresh
checkout, install [OPAM](../README.md#installing-rabbit-via-opam) and create
a local switch with OCaml 5.2.1 or newer.

```sh
opam switch create -y -w . ocaml-base-compiler.5.2.1
eval "$(opam env)"
```

Build the standalone executable and run the interpreter tests.

```sh
dune build interpreter/interpreter.exe
dune runtest interpreter
```

## Run a model

Try [the simplest example](../examples/000_simplest.rab), which has one
process and two event commands.

```sh
dune exec rabbit-interpreter -- examples/000_simplest.rab
```

```text
P1 ::Event()
P1 ::Event2()
Finished after 2 steps.
```

Each event on standard output starts with its process number. `P1` is the
first process in the system declaration. The final status goes to standard
error, so redirecting standard output to a file saves just the events.
When execution blocks, the diagnostic lists the waiting processes, source
locations and required conditions.

## Command-line options

```text
rabbit-interpreter [OPTIONS] MODEL.rab
```

Pass exactly one model. With `dune exec`, put the interpreter options and
model path after the `--` separator.

| Option | Effect |
|---|---|
| `--scheduler=random` | Choose uniformly among runnable processes at each step. This is the default. |
| `--scheduler=round-robin` | Start in declaration order and move each selected process to the back of the queue. Skip blocked processes. |
| `--seed N` | Use an integer seed to reproduce a random schedule with the same build and model. Incompatible with round-robin scheduling. |
| `--max-steps N` | Stop after at most `N` transitions. Supply a positive integer. The default is unlimited. |
| `--help` | Show usage and options. |

Both schedulers take the selected process's first enabled transition. A
process with several matching guards has the same chance of being selected
by the random scheduler as a process with one match. To compare schedules,
run the same two-process model with a fixed seed and then in rotation.

```sh
dune exec rabbit-interpreter -- --scheduler=random --seed 2 examples/015_multi_communication.rab
dune exec rabbit-interpreter -- --scheduler=round-robin examples/015_multi_communication.rab
```

Execution continues until all processes finish, no transition is enabled,
or you interrupt it with Ctrl+C. For a model with an unbounded loop, set a
step limit. Each transition counts, including steps that emit no events.

```sh
dune exec rabbit-interpreter -- --max-steps 40 examples/021_pingpong_loop.rab
```

## Exit codes

If the last allowed transition finishes the model or leaves it blocked,
the interpreter reports that outcome.

| Exit code | Meaning |
|---|---|
| 0 | All processes finished. |
| 1 | File, model or evaluation error. |
| 2 | Invalid command-line arguments. |
| 3 | No process can advance and at least one is blocked. |
| 4 | The step limit was reached with work remaining. |

Use the [terminal debugger](../debugger/README.md) to choose a different
transition, inspect locals or replay a trace.

## OCaml library

```sh
dune build interpreter/rabbit_interpreter.cma
```

A minimal client can use the same steps as the debugger.

```ocaml
open Rabbit_interpreter

let start filename =
  let _, decls = Typer.load (Env.empty ()) filename in
  Engine.initial (Sem.compile decls)
;;

let next state =
  match Engine.choices state with
  | [] -> None
  | step :: _ -> Some (step.events, step.after)
;;
```

## Execution model

- Each state holds the processes, local bindings, registers, a shared multiset
  of facts and the next fresh value. Choosing a step leaves the previous state
  available for reverse execution. The engine lists choices in round-robin
  order, with normal calls ahead of permitted attacks and ties broken by graph
  and fact order.
- One step follows one uncompressed edge of the Section 5 transition graph.
  This includes call entry and exit, guard matching, scope exit and loop
  indicators. Rabbit's explicit `init_process` edges initialize files and
  mutable process variables. The interpreter instantiates each parameterized
  group once with a shared fresh value.
- A guard matches all its linear facts atomically. Access grants persist.
  A process with outgoing edges but no match is blocked. A process with no
  outgoing edges has finished.
- Terms use Rabbit's first-order unifier. Ground terms reduce by the first
  matching equation from left to right, innermost first, with a 1,000-rewrite
  limit per evaluation. Use terminating oriented equations. The interpreter
  does not search for arbitrary valuations modulo equations or synthesize
  attacker deductions. Replay can supply witnessed inputs.

## Build integration

The compiler in `src/` is an executable. Dune shares its frontend sources
at build time. The `locations.sed` rule adds source locations and compression
provenance to generated copies of the semantic graph in the build directory.
Changes to the upstream edge constructors may require updating that rule.
The debugger tests also check the rule names against the actual compiler.
