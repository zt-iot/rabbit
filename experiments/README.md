# Experiments

There are three experiments, each in a directory with the same layout:

| Directory | Rabbit models in `rabbit/` |
| --- | --- |
| `camserver/` | the Cam-Image models of the paper, in four attack settings |
| `benchmarks/` | a family of client–server models that vary one dimension at a time, written by `generate.py` |
| `comparison/` | the Cam-Image model without the file system, also modelled in SAPIC+ (`sapic/`) |

## The benchmarks

Each benchmark model has a client and a server. The client transmits fresh values to the
server, and the models differ in what the client does around each transmission. The base
model, `loops1.structs0.file-none.chan-oneway`, has this client and server:

```
client:  repeat | [] ->                          server:  repeat | [] ->
           new m0 in                                        var w = recv(ch_req) in
           event [::Sent(m0)];                              event [::Recv(w)]
           _ := send(ch_req, m0)                          until | [::False()] -> skip end
         until | [] -> skip end;
         event [::Finish()]
```

A loop `repeat | [] -> ... until | [] -> skip end` runs its body any number of times,
chosen nondeterministically: for every n, some trace runs it exactly n times. The server's
loop never exits. Each model has two lemmas:

- `Reachable` (exists-trace): some trace has `Finish` and `Recv`;
- `Correspondence` (all-traces): every `Recv(x)` is preceded by `Sent(x)`.

The models vary four dimensions, and a model's name gives its values:

- `loops` (0, **1**, 2, 3): how many `repeat` loops are nested around the iteration.
  This is the depth of the nesting, not the number of transmissions: with one loop or more,
  the client can transmit any number of times, but each loop adds loop states and loop-back
  transitions to the model. With 0 loops, the client transmits once.
- `structs` (**0**, 1, 2, 4): before sending, the client passes the fresh value through
  this many structures, in a chain. With 2:
  ```
  new st1 = Cell1(m0) in  let m1 = st1.Cell1 in    (* store m0 in a new structure, read it back *)
  new st2 = Cell2(m1) in  let m2 = st2.Cell2 in
  delete st1.Cell1;  delete st2.Cell2;             (* then m2, equal to m0, is sent *)
  ```
  The structures are local state of the client; they are not sent.
- `file` (**none**, read, readwrite): the client has a file `/data` with initial content
  `"init"`. With `read`, each iteration opens it, reads its content and closes it; the
  content is not used. With `readwrite`, the iteration also overwrites the file with the
  fresh value, so the next iteration reads the previous value. Opening the file allocates
  a file handle, a structure that closing deletes.
- `chan` (**oneway**, reqresp, rpc): how the value reaches the server.
  With `oneway`, the client puts it on a channel and goes on without waiting, so values
  can pile up in the channel. With `reqresp`, the server sends each value back on a second
  channel, and the client waits for it before the next iteration. With `rpc`, the client
  opens a connection to the server before its loops (which allocates a structure for the
  connection), sends each value as a call and waits for the server to return it, and
  closes the connection after its loops, which ends the server's loop.

The base model has the values in bold. Ten models change one dimension of the base, and two
change several: `loops2.structs2.file-read.chan-reqresp` and
`loops3.structs4.file-readwrite.chan-rpc`, 13 models in all.

`benchmarks/generate.py` writes the models to `benchmarks/rabbit/`; edit its `MODELS`
list and rerun it to change the family. The system calls (`send`, `recv`, `fopen`, ...)
are defined in `benchmarks/rabbit/bench_lib.rab`.

## What an evaluation does

Each directory has an evaluator, `evaluate.sh`. For each model `rabbit/MODEL.rab` and each
configuration CONFIG of the experiment (see below), it

1. translates the model with `rabbit --legacy` to the Tamarin model `spthy/MODEL.CONFIG.spthy`;
2. runs Tamarin on it once per lemma LEMMA, with a timeout and optionally a memory limit,
   keeping the end of Tamarin's output in `log/MODEL.CONFIG.LEMMA.log`;
3. records each Tamarin run as one line of `results/runs.tsv`.

At the end it calls `summarize.py`, which writes the results of all three experiments as
LaTeX macros to one file, `experiments/results.tex`. The sample document `tables.tex` builds
the paper's tables from it. The evaluators share their code in `common.sh`.

The lemmas are `Reachable` (R) and `Correspondence` (C) of each model, and, in the
configurations with sub-lemmas, the three sub-lemmas, proved together in one run that is
recorded as `SubLemmas` (S).

## Configurations

A configuration is a choice of Rabbit options for the translation. Its name has two parts:

- Compression: `uncompressed`, `compressed-nocancel` or `compressed`. Compression merges
  consecutive transitions into one Tamarin rule; `--compress false` turns it off. When one
  transition creates a structure and the next reads it, the merge cancels the structure;
  `--cancel-structures false` (`compressed-nocancel`) leaves such pairs unmerged instead.
- Sub-lemmas: `nosublemmas` or `sublemmas`. With sub-lemmas, the Tamarin model contains
  the lemmas `AlwaysStarts__`, `AlwaysStartsWhenEnds__` and `TransitionOnce__` about loops.
  They are marked `reuse`, so Tamarin assumes them when it proves R and C. The option that
  turns them off is `--tag-transition false`: it leaves out the transition tags, and with
  them the sub-lemmas, which are stated in terms of the tags.

| Configuration | Rabbit options | Lemmas |
| --- | --- | --- |
| `uncompressed.nosublemmas` | `--compress false --tag-transition false` | R, C |
| `compressed-nocancel.nosublemmas` | `--cancel-structures false --tag-transition false` | R, C |
| `compressed.nosublemmas` | `--tag-transition false` | R, C |
| `compressed.sublemmas` | (all defaults) | R, C, S |

## What each evaluator runs

`camserver/evaluate.sh` produces the columns of the paper's Cam-Image tables:

| Column | Models | Configuration |
| --- | --- | --- |
| Original | `default`, `parameterized` | `uncompressed.nosublemmas` |
| +Compressed | `default`, `parameterized` | `compressed.nosublemmas` |
| +Sub-lemmas | `default`, `parameterized` | `compressed.sublemmas` |
| +Assume | `dyncheck`, `parameterized.dyncheck` | `compressed.sublemmas` |

+Assume uses the same configuration as +Sub-lemmas, `compressed.sublemmas`, on different
models: `dyncheck` and `parameterized.dyncheck` are the default and parameterized systems
with user-annotated assumptions added. The two columns differ only in the model.
Each model exists in four attack settings: eavesdropping and tampering (no suffix),
eavesdropping only (`.notampering`), tampering only (`.nopassive`) and neither
(`.noattack`). That makes 8 models × 7 runs (R and C in
the first two configurations, R, C and S in the third) and 8 `dyncheck` models × 3 runs,
80 Tamarin runs in all.

`benchmarks/evaluate.sh` translates each of the 13 models in all four configurations,
including `compressed-nocancel.nosublemmas`: 13 × 9 = 117 Tamarin runs.

`comparison/evaluate.sh` compares Rabbit with SAPIC+ and ProVerif on one system, the default
Cam-Image system (eavesdropping and tampering) without the file system. Its two models are

- `rabbit/default.nofile.rab`: `camserver/rabbit/default.rab` with the two read-only files
  replaced by their contents. The TA signs with `priv_k` itself, instead of reading
  `enc(priv_k, sym_k)` from `/secret/priv` and decrypting it, and the server holds `pk(priv_k)`,
  instead of reading it from `/secret/pub`.
- `sapic/default.nofile.spthy`: the same system in SAPIC+, written by hand. Loops are encoded
  with private channels (a loop body runs when it receives a token on one channel, and the
  loop ends with a token on another) and guarded choice with a lock channel.

The evaluator runs Rabbit in the three configurations of the Cam-Image tables (R and C, and S
with sub-lemmas), Tamarin on the SAPIC+ model (configuration `sapic`), and ProVerif on the
SAPIC+ model exported by `tamarin-prover -m=proverif`, one file per lemma in `pv/`
(configuration `proverif`): 7 + 2 + 2 = 11 runs. SAPIC+ and ProVerif use no auxiliary
lemmas; the sub-lemmas are specific to Rabbit's translation.

## Running

Requirements: Rabbit built from this repository (`dune build`), Tamarin 1.10.0 with
Maude 2.7.1, Python 3, and `timeout` (macOS: `brew install coreutils`); for `comparison/`
also ProVerif 2.05.

```sh
cd experiments
MEM=100 camserver/evaluate.sh
MEM=100 benchmarks/evaluate.sh
MEM=100 comparison/evaluate.sh
pdflatex tables.tex
```

Settings are environment variables:

| Variable | Meaning | Default |
| --- | --- | --- |
| `TIMEOUT` | Tamarin timeout per run, in minutes | 60 |
| `CORES` | Tamarin cores, `+RTS -N` | 4 |
| `MEM` | memory limit per run, in GB (a whole number, not a percentage); a run above it is killed | none |
| `RABBIT` | Rabbit executable | `rabbit` |

Set `MEM` to about 80% of the machine's memory, e.g. `MEM=100` on a 128 GB machine.
Without a limit, a run can swap, which makes its time meaningless, or be killed by the system. On macOS the limit applies to the
memory footprint of Tamarin and Maude, which includes compressed and swapped memory.
Arguments such as `rabbit/default.rab` restrict an evaluator to these models.

The evaluator skips runs that `runs.tsv` already records with the same `TIMEOUT` and
`CORES`, so after an interruption it resumes where it stopped. It skips a run only if the
last such line has exit 0, 124 or 200; a run that ended in an error, such as a Tamarin
killed from outside (137, 143), runs again. Ctrl-C stops the current
run, which is then not recorded. Delete `runs.tsv` to start over. `results/env-*.txt`
records the commit, the tools and the machine of each start.

## Where the numbers come from

Each line of `results/runs.tsv` is one Tamarin run:

| Field | Content |
| --- | --- |
| `model`, `config`, `lemma` | which run; its log is `log/MODEL.CONFIG.LEMMA.log` |
| `exit` | 0 finished, 124 timeout, 200 memory limit, anything else an error |
| `wall_seconds` | wall-clock time of the run, including Tamarin's start-up |
| `timeout_minutes`, `cores` | the settings of the run |
| `finished` | date and time the run ended |

If a run was recorded more than once, the last line counts.
`experiments/results.tex` defines three macros. The arguments of the first two are the names
in `runs.tsv`:

- `\restime{MODEL}{CONFIG}{LEMMA}`, e.g. `\restime{default.notampering}{compressed.sublemmas}{Correspondence}`.
  If `exit` is 0, it is the processing time that Tamarin prints at the end of the log,
  rounded to seconds, in bold if the log reports a lemma as falsified. Otherwise it is
  `TO` (124), `OoM` (200, or a log that ends with Tamarin's own `out of memory`) or `error EXIT`.
  A run that finished but whose log has no verdict is `error 0`. For ProVerif (configuration `proverif`), which prints no processing
  time, it is `wall_seconds`, and a query that ProVerif cannot prove prints as `SECONDS (?)`.
- `\restrans{MODEL}{CONFIG}`: the number of transitions of `spthy/MODEL.CONFIG.spthy`,
  counted as its rules other than the `Init__` and `Const__` rules.
- `\resenv{DIR}{KEY}`: the environment of the experiment `DIR` (`camserver`, `benchmarks` or
  `comparison`), from its `results/env-*.txt`. KEY is `commit` (abbreviated, with `+` if
  there were uncommitted changes), `tamarin`, `maude`, `proverif`, `machine`, `timeout`
  (minutes), `cores`, `mem` (e.g. `100 GB` or `none`), `runs` (the number of runs in
  `runs.tsv`), or `first` and `last` (the date of the first start and of the end of the last
  run). It uses the starts that recorded the runs in `runs.tsv`: the last start before the
  first run ended, and the later ones. If they differ in a value, for example a resume with
  another Maude, it gives all their values separated by ` / `. `tables.tex` prints these under
  each table.

A run that is not in `runs.tsv` prints as a bold `??`. `summarize.py` describes how to
change the way the results print. In `tables.tex`, `\camrow` and `\benchrow` show which
model and configuration each cell of a row uses. To use the results in a paper, copy
`results.tex` and the table code.

## Keeping the results

`results.tex` is computed from each experiment's `results/` (`runs.tsv` and the `env-*.txt`
files), the logs in `log/` (which contain the times and verdicts) and the translated models in
`spthy/` (which give the numbers of transitions). Keep them to check `results.tex` or to
recompute it with `python3 summarize.py`. Each log holds at most the last 10 MB of Tamarin's output.

## The results of the paper

`paper-results/` holds the run that the paper reports: all 208 runs of the three experiments,
made with commit `ee64659` (recorded in the `env-*.txt` files), one run at a time, on an
Apple M3 Ultra (32 cores, 512 GB) with `TIMEOUT=60 CORES=4 MEM=400`.  The four SAPIC+ and
ProVerif runs of `comparison/` were made again with commit `8f6faf5`, which fixes the SAPIC+
model (deadlocks, and the code that starts each loop being replicated with the loop's body); the
Rabbit models of `comparison/` are the same in both commits:

| Path | Content |
| --- | --- |
| `results.tex` | the results, as `summarize.py` writes them |
| `camserver/`, `benchmarks/`, `comparison/` | each experiment's `results/` and `spthy/`, and `comparison/pv/` |
| `logs.tar.xz` | the logs of all runs, `DIR/log/` for each experiment |

To check `results.tex`, recompute it from these files:

```sh
cd paper-results
tar -xJf logs.tar.xz
cp ../summarize.py . && python3 summarize.py   # rewrites results.tex; git diff shows no change
```

The evaluators do not use `paper-results/`: a new run writes to each experiment's own
`results/`, `log/` and `spthy/`.
