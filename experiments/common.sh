# Shared by the evaluators camserver/, benchmarks/ and comparison/evaluate.sh, sourced from
# their directory.
#
# Settings (environment variables):
#   TIMEOUT=60      Tamarin timeout per run in minutes (as in the paper)
#   CORES=4         Tamarin cores, +RTS -N (as in the paper)
#   MEM=GB          kill a run when the memory of Tamarin and Maude exceeds GB (whole GB;
#                   default: no limit).  On macOS this is the footprint, which includes
#                   compressed and swapped memory.
#   RABBIT=rabbit   Rabbit executable
#
# verify MODEL CONFIG translates rabbit/MODEL.rab to spthy/MODEL.CONFIG.spthy and runs
# Tamarin once per lemma, logging to log/MODEL.CONFIG.LEMMA.log (the last 10 MB
# of the output, which contain the results) and appending a line to results/runs.tsv.
# verify_sapic MODEL runs Tamarin on the SAPIC+ model sapic/MODEL.spthy (configuration sapic),
# then exports it to ProVerif once per lemma, to pv/MODEL.proverif.LEMMA.pv, and runs ProVerif
# on each (configuration proverif).
# Exit codes there: 0 finished, 124 timeout, 200 memory limit, other: error.
# A run is skipped when its last line in runs.tsv with the same TIMEOUT and CORES has exit
# 0, 124 or 200, so an interrupted script resumes where it stopped and reruns the runs that
# ended in an error (e.g. a Tamarin killed from outside); delete runs.tsv to start over.

set -u
: "${TIMEOUT:=60}" "${CORES:=4}" "${MEM:=}" "${RABBIT:=rabbit}"

if command -v timeout > /dev/null; then TIMEOUT_CMD=timeout
elif command -v gtimeout > /dev/null; then TIMEOUT_CMD=gtimeout
else echo "timeout not found (macOS: brew install coreutils)" >&2; exit 1; fi
command -v "$RABBIT" > /dev/null || { echo "rabbit not found: $RABBIT" >&2; exit 1; }
command -v tamarin-prover > /dev/null || { echo "tamarin-prover not found" >&2; exit 1; }

mkdir -p spthy log results
[[ -f results/runs.tsv ]] ||
  printf 'model\tconfig\tlemma\texit\twall_seconds\ttimeout_minutes\tcores\tfinished\n' > results/runs.tsv
{
  echo "start: $(date '+%F %T %Z')"
  echo "commit: $(git rev-parse HEAD 2> /dev/null)$(git diff --quiet HEAD -- .. ../../src 2> /dev/null || echo ' with uncommitted changes')"
  echo "rabbit: $(command -v "$RABBIT")"
  tamarin-prover --version 2>&1 | grep -E '^(Tamarin|Maude) version'
  if command -v proverif > /dev/null; then proverif --help 2>&1 | head -1 | cut -d. -f1-2; fi
  echo "machine: $(uname -sm), $(sysctl -n machdep.cpu.brand_string hw.ncpu hw.memsize 2> /dev/null | paste -sd' ' -)"
  echo "TIMEOUT=$TIMEOUT CORES=$CORES MEM=$MEM"
} | tee "results/env-$(date +%Y%m%d-%H%M%S).txt"

# Ctrl-C also stops the current run, which the signal does not reach: it runs in the
# background, and timeout puts it in a process group of its own.  The run is not recorded.
RUN_PID=
trap '[[ -n $RUN_PID ]] && kill $(descendants $RUN_PID) 2> /dev/null; exit 130' INT TERM

verify() {  # MODEL CONFIG
  local opts
  case $2 in
    uncompressed.nosublemmas)        opts="--compress false --tag-transition false" ;;
    compressed-nocancel.nosublemmas) opts="--cancel-structures false --tag-transition false" ;;
    compressed.nosublemmas)          opts="--tag-transition false" ;;
    compressed.sublemmas)            opts="" ;;
    *) echo "unknown configuration: $2" >&2; exit 1 ;;
  esac
  # shellcheck disable=SC2086
  "$RABBIT" --legacy "rabbit/$1.rab" $opts -o "spthy/$1.$2.spthy" > /dev/null ||
    { echo "rabbit failed: $1 $2" >&2; exit 1; }
  run "$1" "$2" Reachable
  run "$1" "$2" Correspondence
  if [[ $2 == *.sublemmas ]]; then run "$1" "$2" SubLemmas; fi
}

verify_sapic() {  # MODEL
  local lemma
  cp "sapic/$1.spthy" "spthy/$1.sapic.spthy"
  run "$1" sapic Reachable
  run "$1" sapic Correspondence
  mkdir -p pv
  for lemma in Reachable Correspondence; do
    tamarin-prover "spthy/$1.sapic.spthy" --lemma="$lemma" -m=proverif > "pv/$1.proverif.$lemma.pv" 2> /dev/null ||
      { echo "ProVerif export failed: $1 $lemma" >&2; exit 1; }
    run "$1" proverif "$lemma"
  done
}

run() {  # MODEL CONFIG LEMMA
  local spthy=spthy/$1.$2.spthy log=log/$1.$2.$3.log prove=(--prove="$3") cmd
  local start pids killed=false rc
  recorded "$1" "$2" "$3" && return
  [[ $3 == SubLemmas ]] && prove=(--prove=AlwaysStarts__ --prove=AlwaysStartsWhenEnds__ --prove=TransitionOnce__)
  if [[ $2 == proverif ]]; then cmd=(proverif "pv/$1.$2.$3.pv")
  else cmd=(tamarin-prover "$spthy" +RTS -N"$CORES" -RTS "${prove[@]}" --quiet); fi
  echo "[$(date '+%F %T')] $1 $2 $3"
  start=$(date +%s)
  ( set -o pipefail
    "$TIMEOUT_CMD" $((TIMEOUT * 60)) "${cmd[@]}" < /dev/null 2>&1 | tail -c 10000000 > "$log" ) 2> /dev/null &
  RUN_PID=$!
  while [[ -n $MEM ]] && kill -0 $RUN_PID 2> /dev/null; do  # memory watchdog
    sleep 2
    pids=$(pgrep -P $RUN_PID -x $TIMEOUT_CMD) || continue
    pids=$(descendants "$pids")
    # shellcheck disable=SC2086
    if (( $(mem_kb $pids) > MEM * 1048576 )); then
      killed=true
      # shellcheck disable=SC2086
      kill -9 $pids 2> /dev/null  # timeout, tamarin-prover and maude, but not tail
      break
    fi
  done
  wait $RUN_PID
  rc=$?
  RUN_PID=
  if $killed; then rc=200; echo "killed: memory above $MEM GB" >> "$log"; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" $rc $(( $(date +%s) - start )) \
    "$TIMEOUT" "$CORES" "$(date '+%F %T')" >> results/runs.tsv
}

recorded() {  # MODEL CONFIG LEMMA: its last line in runs.tsv (same TIMEOUT, CORES) has exit 0, 124 or 200
  awk -F'\t' -v m="$1" -v c="$2" -v l="$3" -v t="$TIMEOUT" -v n="$CORES" '
    $1 == m && $2 == c && $3 == l && $6 == t && $7 == n { e = $4 }
    END { exit !(e == "0" || e == "124" || e == "200") }' results/runs.tsv
}

descendants() {  # PID: the process and its descendants
  local p
  echo -n "$1"
  for p in $(pgrep -P "$1"); do echo -n " $(descendants "$p")"; done
}

mem_kb() {  # PID...: their total memory in KB
  if [[ $(uname) == Darwin ]]; then  # footprint, as top reports it, e.g. 512K, 3G
    local args=() p
    for p in "$@"; do args+=(-pid "$p"); done
    top -l 1 -stats pid,mem "${args[@]}" | awk '$1 ~ /^[0-9]+$/ {
      v = $2; gsub(/[+-]/, "", v); u = substr(v, length(v))
      s += v * (u == "K" ? 1 : u == "M" ? 1024 : u == "G" ? 1048576 : u == "T" ? 1073741824 : 1 / 1024) }
      END { print int(s) }'
  else  # resident memory
    ps -o rss= -p "$(IFS=,; echo "$*")" | awk '{ s += $1 } END { print s + 0 }'
  fi
}
