# Rabbit terminal debugger

From the repository root, install Rabbit's dependencies in the active OCaml
switch and start the debugger. Skip the first command if the switch is up to date.

```sh
opam install . --deps-only
dune exec debugger/debugger.exe -- examples/010_self_communication.rab
```

At the `rabbit>` prompt, enter these commands one per line to inspect a
received value, undo the event and emit it again.

```text
break event Received
continue
print one
back
step
continue
trace
quit
```

`print one` displays `one = 1`. After `back`, the process is just before
`Received` on line 21. The next `step` emits it again. The final `trace`
shows `Sent`, `Received` and `Valid` once each because undoing a step also
removes its events from the current trace.

## Reading debugger output

### Process status

`status` prints one row per process. To reproduce this row in
[`010_self_communication.rab`](../examples/010_self_communication.rab),
enter `break event Received`, `continue`, then `status` in a fresh session.

```text
P1 alice @0.6 examples/010_self_communication.rab:22 case_in__35
```

| Field | Meaning |
|---|---|
| `P1` | Process instance 1. Use the number alone in commands such as `locals 1`. |
| `alice` | Name of the Rabbit process template. |
| `@0.6` | Alice's program counter, the current vertex in her transition graph. |
| `examples/010_self_communication.rab:22` | Source file and line of the displayed transition. Here line 22 starts the `case` command. |
| `case_in__35` | A transition that enters a case branch. The compiler assigns the suffix `__35` to distinguish this transition from others. |

When several transitions leave the current vertex, `status` displays the
first one in graph order. Use `choices` to see which transitions can actually
run. During replay, `choices` shows only the next planned step.

### How the program counter changes

Section 5.1 of the journal paper identifies each vertex by a sequence of integer
pairs. The debugger prints each pair as `branch.position`, starting at zero.
An underscore separates nested pairs, with the outermost pair first.
**The position is local to the graph.** Alice has already taken 12 steps
when she reaches `@0.6` in this example. Some of those steps ran inside
`send` and `recv`.

Starting at the breakpoint above, alternate `step` and `status` to follow
the branch.

| Program counter | What Alice will do next |
|---|---|
| `@0.6` | Test the guard `one = 1` and enter the matching branch. |
| `@0.6_0.0` | Execute the first command in branch 0, which emits `::Valid()`. |
| `@0.6_0.1` | Leave the branch via `case_out`. |
| `@0.7` | Resume in the outer context and remove `one` from scope. |
| `@0.8 finished` | Alice has no outgoing transitions. |

### Blocked processes, bindings and facts

At startup, [`020_pingpong.rab`](../examples/020_pingpong.rab) shows Alice
waiting for a message while Bob can run.

```text
P1 alice @0.0 stuck examples/020_pingpong.rab:7 case_in__14 requires chan::ping(n__3), Access(chan, .)
P2 bob @0.0 examples/020_pingpong.rab:18 new_intro__22
```

`stuck` means every outgoing transition is currently blocked. The conditions
after `requires` describe the guards, with alternatives separated by `or`.
Alice needs both a matching message and permission to access `chan` directly
(`.`). The list includes conditions that may already hold. Here Bob can
unblock Alice by sending a message.

Enter `step` three times, then `facts` and `choices`. The last two commands
print these rows.

```text
shared chan::ping(#1)
1. P1 alice examples/020_pingpong.rab:7 case_in__14 [n = #1]
```

- `shared` marks a fact available across processes. A prefix such as `P1`
  on a fact identifies its owner.
- `#1` is a fresh value Bob created. The compiler calls Alice's guard
  variable `n__3` internally and the debugger displays its source name `n`
  in bindings.
- `1.` is the choice number for `step 1`. The brackets show the binding
  that this choice will make. After the step, `locals 1` shows `n = #1`
  and `facts` no longer lists the consumed message.
- `P1 register = ()` shows the process's result register. `()` is the
  Rabbit unit value. Other lines from `locals` show in-scope bindings.

`trace` lists emitted events such as `P2 ::Ping(#1)`. `history` lists every
executed transition, including silent steps such as creating the fresh value
and putting the message on the channel.

## Choose which process runs next

The [standalone interpreter](../interpreter/README.md) schedules processes
randomly by default. In the debugger, `continue` and plain `step` take the
first enabled choice in round-robin order. To select a different process,
start a session with two processes.

```sh
dune exec debugger/debugger.exe -- examples/015_multi_communication.rab
```

```text
choices
step 2
status
break event Received
continue
print one 2
quit
```

Here the second initial choice runs Bob. The number in `step 2` selects a
row of the current `choices` list, which can change after each transition.
The number in `print one 2` is the process ID for Bob (`P2`).

## Commands

| Command | Effect |
|---|---|
| `status`, `choices` | Show process positions and blocking conditions, or list numbered enabled steps. |
| `step [N]`, `s [N]` | Take one step. N selects a choice, defaulting to the first. |
| `continue [N]`, `c [N]` | Run up to N steps, defaulting to 10,000. |
| `back [N]`, `b [N]` | Undo N steps, defaulting to one. This restores the schedule, facts, fresh names and replay position. |
| `break line 21`, `break file.rab:21` | Stop before the scheduled edge at that command or guard. Multiple edges may share a line. |
| `break event Received` | Stop after the event. LoopIn, LoopBack and LoopOut are also events. |
| `break stuck` | Stop on an initially or newly blocked process even when others can proceed. Continue to let other processes run. |
| `breaks`, `clear [ID]` | List breakpoints, clear one or clear all. |
| `locals [PID]`, `print NAME [PID]` | Show the register and locals or one binding. Use a numeric PID such as 2. The default is the focused process. |
| `facts`, `trace`, `history` | Show current facts, emitted events or the full step history. |
| `rules` | Show compressed Tamarin rule names and their constituent Rabbit steps. |
| `replay FILE [GRAPH]` | Validate a trace and run from the start up to a breakpoint or the trace end. GRAPH defaults to 1. |
| `live`, `restart` | Leave replay at the current state, or start fresh. Both retain breakpoints. |
| `help`, `quit` | List commands or exit. |

## Tamarin replay

Use the same Rabbit source and compiler revision that produced the theory.
Export the solved Tamarin graph in JSON with protocol rules, fact metadata and
dependency edges retained. Prefer an unsimplified graph. From the debugger
session for `examples/010_self_communication.rab`, try the included fixture.

```text
break event Received
replay debugger/tests/communication.json
locals
back
continue
continue
```

The importer accepts a `graphs` array or a single graph with `jgNodes` and
`jgEdges`. It orders nodes by dependencies, including clustered nodes, and
selects one order for independent steps. It expands compressed rules into
the original Rabbit edges. Each step must be enabled. State conclusions and
available message payloads help select among multiple matches. The importer
reports unresolved ambiguity and preserves the previous session on failure.
The JSON examples under `tests/` are hand-built fixtures using compiler rule
names.

An ordered text file with one exact generated rule name per line also works
for unambiguous paths without external inputs. Blank lines and lines starting
with `#` are ignored. Proof-search logs and event lists lack the rule schedule.

### Limits

- Replay targets Rabbit's current compiler, with or without compression.
  Legacy theories and repeated generation of the same group are unsupported.
- The debugger trusts concrete `In` premises in the witness and reports their
  `K` events with the consuming rule. It does not independently verify
  intruder deductions. Symbolic constraints, hidden steps, abbreviations
  and ambiguous matches can prevent reconstruction.
- Replay checks executable Rabbit steps and available metadata. It does not
  verify the proof or establish that the chosen interleaving is unique.
  See the [interpreter notes](../interpreter/README.md) for term evaluation.

Run `dune runtest interpreter debugger` for the library and CLI tests.
