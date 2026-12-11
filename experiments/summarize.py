#!/usr/bin/env python3
r"""Write experiments/results.tex from the results of the experiments camserver, benchmarks and
comparison: for each one that has DIR/results/runs.tsv, from that file, the logs DIR/log/, the
translated models DIR/spthy/ and the environment files DIR/results/env-*.txt.

Usage: python3 summarize.py   (the evaluators call it at the end)

results.tex defines three macros, with MODEL, CONFIG and LEMMA as in runs.tsv:
  \restime{MODEL}{CONFIG}{LEMMA}   Tamarin's processing time, rounded to whole seconds, e.g.
                                   \restime{default.notampering}{compressed.sublemmas}{Correspondence}
  \restrans{MODEL}{CONFIG}         number of transitions: the rules except Init__ and Const__
  \resenv{DIR}{KEY}                the environment of the experiment DIR, for KEY one of
                                   commit (abbreviated, with + if there were uncommitted
                                   changes), tamarin, maude, proverif, machine, timeout
                                   (minutes), cores, mem (e.g. "100 GB" or "none"), runs (the
                                   number of runs), first and last (the date of the first start
                                   and of the end of the last run)
A falsified lemma is \resfalsified{SECONDS}.  A run that did not finish is \resto (timeout),
\resoom (memory limit, or Tamarin stopped itself with "out of memory") or \reserror{EXIT}
(also EXIT 0 when the log has no verdict).
For CONFIG proverif, SECONDS is the wall-clock time of the run (ProVerif prints no processing
time), and a query that ProVerif cannot prove is \resinconclusive{SECONDS}.
A missing entry is \resmissing.  Define these before \input to change how they look.

\resenv takes the environment files of the starts that recorded the runs in runs.tsv: the last
start before the first run ended and the starts after it.  When these starts differ in a value,
\resenv gives all their values, separated by " / ".
"""

import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXPERIMENTS = ["camserver", "benchmarks", "comparison"]
SUBLEMMAS = ["AlwaysStarts__", "AlwaysStartsWhenEnds__", "TransitionOnce__"]

PREAMBLE = r"""\providecommand{\resfalsified}[1]{\textbf{#1}}
\providecommand{\resto}{TO}
\providecommand{\resoom}{OoM}
\providecommand{\reserror}[1]{error #1}
\providecommand{\resinconclusive}[1]{#1 (?)}
\providecommand{\resmissing}{\textbf{??}}
\providecommand{\restime}[3]{\ifcsname restime/#1/#2/#3\endcsname\csname restime/#1/#2/#3\endcsname\else\resmissing\fi}
\providecommand{\restrans}[2]{\ifcsname restrans/#1/#2\endcsname\csname restrans/#1/#2\endcsname\else\resmissing\fi}
\providecommand{\resenv}[2]{\ifcsname resenv/#1/#2\endcsname\csname resenv/#1/#2\endcsname\else\resmissing\fi}
"""


def proverif_cell(log, wall):
    # Tamarin exports an exists-trace lemma as a query of the form "query ... event(...)", which
    # ProVerif reports as "RESULT not ... is false" when it finds a trace; an all-traces lemma
    # is reported as "RESULT ... is true" when proved.
    m = re.search(r"^RESULT (.*) (is true|is false|cannot be proved)\.$", log, re.M)
    if m is None:
        return r"\reserror{0}"
    if m.group(2) == "cannot be proved":
        return rf"\resinconclusive{{{wall}}}"
    falsified = (m.group(2) == "is true") == bool(re.match(r"not\b", m.group(1)))
    return rf"\resfalsified{{{wall}}}" if falsified else str(wall)


def cell(d, model, config, lemma, rc, wall):
    if rc == 124:
        return r"\resto"
    if rc == 200:
        return r"\resoom"
    log_file = d / "log" / f"{model}.{config}.{lemma}.log"
    log = log_file.read_text(errors="replace") if log_file.exists() else ""
    if rc != 0:
        # Tamarin that runs out of memory below the memory limit stops itself with this message
        if log.rstrip().endswith("tamarin-prover: out of memory"):
            return r"\resoom"
        return rf"\reserror{{{rc}}}"
    if config == "proverif":
        return proverif_cell(log, wall)
    seconds = re.search(r"processing time: ([\d.]+)s", log)
    verdicts = [re.search(rf"^\s+{l} \((?:all-traces|exists-trace)\): (verified|falsified)", log, re.M)
                for l in (SUBLEMMAS if lemma == "SubLemmas" else [lemma])]
    if seconds is None or None in verdicts:
        return rf"\reserror{{{rc}}}"
    t = int(float(seconds.group(1)) + 0.5)  # halves round up, unlike round()
    return rf"\resfalsified{{{t}}}" if any(v.group(1) == "falsified" for v in verdicts) else str(t)


def tex(s):
    return re.sub(r"[\\{}$&#^_%~]", lambda m: {"\\": r"\textbackslash{}", "~": r"\textasciitilde{}",
                                               "^": r"\textasciicircum{}"}.get(m[0], "\\" + m[0]), s)


def parse_env(text):
    """The values of an env-*.txt file written by common.sh."""
    env = {}
    for line in text.splitlines():
        if m := re.match(r"commit: (\w{7})\w*( with uncommitted changes)?", line):
            env["commit"] = m[1] + ("+" if m[2] else "")  # + marks uncommitted changes
        elif m := re.match(r"(Tamarin|Maude) version (\S+)", line):
            env[m[1].lower()] = m[2]
        elif m := re.match(r"Proverif (\S+)", line, re.I):
            env["proverif"] = m[1]
        elif m := re.match(r"machine: (.*)", line):
            # e.g. "Darwin arm64, Apple M2 Ultra 24 137438953472": CPU, cores, memory in bytes
            m2 = re.fullmatch(r"(.*?) (\d+) (\d+)", m[1])
            env["machine"] = f"{m2[1]}, {m2[2]} cores, {int(m2[3]) // 2**30} GB" if m2 else m[1]
        elif line.startswith("TIMEOUT="):
            for k, v in re.findall(r"(\w+)=(\S*)", line):
                env[k.lower()] = v or "none"
            if env.get("mem", "none") != "none":
                env["mem"] += " GB"
    return env


def environment(d, runs):
    """The \\resenv values of the experiment d, whose runs.tsv has the rows runs."""
    finished = sorted(r["finished"] for r in runs)
    # env-YYYYmmdd-HHMMSS.txt, named after the start; sorted by start
    starts = sorted((f.stem[4:], f) for f in (d / "results").glob("env-*.txt"))
    first_end = finished[0].replace("-", "").replace(":", "").replace(" ", "-") if finished else ""
    before = [i for i, (t, _) in enumerate(starts) if t <= first_end]
    starts = starts[before[-1] if before else 0:]
    values = {}
    for _, f in starts:
        for k, v in parse_env(f.read_text()).items():
            values.setdefault(k, [])
            if v not in values[k]:
                values[k].append(v)
    env = {k: " / ".join(v) for k, v in values.items()}
    env["runs"] = str(len(runs))
    if starts:
        t = starts[0][0]
        env["first"] = f"{t[:4]}-{t[4:6]}-{t[6:8]}"
    if finished:
        env["last"] = finished[-1][:10]
    return env


def summarize(d):
    """The lines of results.tex for the experiment d."""
    with open(d / "results" / "runs.tsv") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    runs = {(r["model"], r["config"], r["lemma"]): (int(r["exit"]), int(r["wall_seconds"]))  # the last run wins
            for r in rows}
    lines = [f"% {d.name}"]
    for (model, config, lemma), (rc, wall) in sorted(runs.items()):
        lines.append(rf"\expandafter\def\csname restime/{model}/{config}/{lemma}\endcsname"
                     rf"{{{cell(d, model, config, lemma, rc, wall)}}}")
    for model, config in sorted({k[:2] for k in runs if k[1] not in ("sapic", "proverif")}):
        spthy = (d / "spthy" / f"{model}.{config}.spthy").read_text()
        n = len(re.findall(r"^rule (?!Init__|Const__)", spthy, re.M))
        lines.append(rf"\expandafter\def\csname restrans/{model}/{config}\endcsname{{{n}}}")
    for k, v in sorted(environment(d, rows).items()):
        lines.append(rf"\expandafter\def\csname resenv/{d.name}/{k}\endcsname{{{tex(v)}}}")
    return lines


def main():
    lines = ["% Generated by experiments/summarize.py.", PREAMBLE]
    for name in EXPERIMENTS:
        if (ROOT / name / "results" / "runs.tsv").exists():
            lines += summarize(ROOT / name)
    (ROOT / "results.tex").write_text("\n".join(lines) + "\n")
    print(f"wrote {ROOT / 'results.tex'}")


if __name__ == "__main__":
    main()
