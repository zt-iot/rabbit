# Shared by camserver/evaluate.sh and benchmarks/evaluate.sh, sourced from their directory.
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
# Exit codes there: 0 finished, 124 timeout, 200 memory limit, other: error.
# Runs already in runs.tsv with the same TIMEOUT and CORES are skipped, so an interrupted
# script resumes where it stopped; delete runs.tsv to start over.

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

run() {  # MODEL CONFIG LEMMA
  local spthy=spthy/$1.$2.spthy log=log/$1.$2.$3.log prove=(--prove="$3")
  local start pids killed=false rc
  cut -f1-3,6,7 results/runs.tsv | grep -qxF "$1"$'\t'"$2"$'\t'"$3"$'\t'"$TIMEOUT"$'\t'"$CORES" && return
  [[ $3 == SubLemmas ]] && prove=(--prove=AlwaysStarts__ --prove=AlwaysStartsWhenEnds__ --prove=TransitionOnce__)
  echo "[$(date '+%F %T')] $1 $2 $3"
  start=$(date +%s)
  ( set -o pipefail
    "$TIMEOUT_CMD" $((TIMEOUT * 60)) tamarin-prover "$spthy" +RTS -N"$CORES" -RTS "${prove[@]}" --quiet \
      < /dev/null 2>&1 | tail -c 10000000 > "$log" ) 2> /dev/null &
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
