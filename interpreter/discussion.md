# Rabbit interpreter discussion

## Request

The user asked for a Rabbit interpreter and debugger with stepping, line, event
and stuck breakpoints, reverse stepping, local inspection and replay. They
pointed to Section 5 of the journal paper, requested notice of design decisions
before implementation and asked to keep this log under interpreter/.

## Proposed decisions

After reviewing Sections 5.1–5.3, I proposed a terminal debugger with one
uncompressed transition per step, deterministic scheduling and an explicit
choice of enabled transitions. A blocked process may resume when another
process changes the facts. Termination is separate.

I asked whether replay should take an execution log, Rabbit events or an
external trace, and whether generation and attacker actions should be explicit
or automatically explored. The implementation defaults are a saved execution
log and explicit actions. Events alone omit silent transitions, so cannot
uniquely identify a run. These are proposed defaults, not user confirmations.

I will reuse Rabbit's frontend and Sem.compile. The graph omits source
locations on edges, so the interpreter build will retain them locally.
Equations will be used as directed rewrite rules for concrete execution.

## User clarifications

- Replay should consume a trace produced by Tamarin from a translated Rabbit model.
- Unbounded numbers of processes are unnecessary for now.

I therefore target the current Rabbit compiler's rule names, with expansion
of compressed rules into their original steps. I use one instance per group
and one shared fresh parameter within each parameterized group. Tamarin
proof-search logs and event lists alone do not specify the applied rules.

## Directory layout

The user explicitly requested separate interpreter/ and debugger/ directories.
The interpreter library and its tests stay under interpreter/. The terminal
debugger, Tamarin replay and their tests live in the sibling debugger/
directory. This supersedes the original interpreter-only scope for debugger
files. The compiler sources remain unchanged.

The user asked about a better directory structure. I recommended keeping the
two sibling directories with a one-way dependency on the interpreter library,
separate Dune targets, tests and documentation. The user agreed.

## Implementation notes

Replay now uses Tamarin JSON graphs or ordered generated rule names. The
original saved-log proposal was superseded. Tamarin input premises supply
external values. The debugger does not explore unbounded generations or
intruder deductions. Tests use compiler output and hand-built JSON fixtures.
No live Tamarin executable was available for an end-to-end export test.

## Standalone execution

The user asked how to execute the interpreter, then confirmed they wanted a
standalone executable. I added `rabbit-interpreter` under interpreter/. It
uses the engine's default scheduling order. I chose the debugger's 10,000-step
limit as a configurable default and separated events on standard output from
status messages on standard error.

## Parallel process scheduling

The user observed that Alice always emitted the first event in
`015_multi_communication.rab` and asked whether execution was deterministic.
The original standalone runner always took the engine's first choice, giving
the first declared runnable process the first turn. The standalone default
now samples a runnable process at each transition. Within a process the first
enabled choice still wins. The debugger keeps explicit choice selection.
`--seed N` reproduces a run and `--round-robin` preserves the original policy.

## Standalone options

The user preferred one scheduler option and requested unlimited execution by
default. The standalone runner now accepts `--scheduler=random` (the default)
and `--scheduler=round-robin` in place of the earlier flag. The previous
10,000-step cap is removed. A positive `--max-steps N` sets an explicit cap.
The interactive debugger keeps its existing continuation limit.
