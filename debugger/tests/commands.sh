set -eu
debugger=$1
compiler=$2
run() {
    output=$(printf '%b\n' "$2" | "$debugger" ../examples/"$1"_*.rab)
}
expect() {
    if ! printf '%s\n' "$output" | grep -Fq "$1"; then
        printf 'Missing %s in\n%s\n' "$1" "$output" >&2
        exit 1
    fi
}
run 000 'break 10\ncontinue\ntrace'
expect 'Line breakpoint before'
expect '::Event()'
if echo "$output" | grep -Fq '::Event2()'; then exit 1; fi
run 020 'step\nlocals\nback\nstep\ncontinue'
expect 'n = #1'
expect '::Valid(#1)'
run 050 'step\nstep\nchoices\nstep 2\ncontinue'
expect 'tamper_id_attack_in'
expect '::Invalid()'
run 142 'break stuck\ncontinue\nback\nfacts'
expect 'Stuck breakpoint at P1'
expect 'requires Structure(S, #1'
expect 'P1 Structure(S, #1, 1,2,3)'
run 010 'break event Received\nreplay tests/communication.json\nprint one\nback\nstep\ncontinue'
expect 'Replaying 16 Rabbit steps'
expect 'Event breakpoint after'
expect 'one = 1'
expect 'Replay complete'
expect '::Valid()'
run 051 'replay tests/attack.json'
expect '::Invalid()'
expect 'Replay complete'
# For this single-path model the emitted rules are in execution order.
for compress in true false; do
    "$compiler" --compress "$compress" -o model.spthy ../examples/010_*.rab
    sed -n 's/^rule \([^[]*\).*/\1/p' model.spthy > witness.trace
    run 010 'replay witness.trace\nreplay witness.trace'
    test "$(echo "$output" | grep -c 'Replay complete')" -eq 2
done
echo wrong_rule > bad.trace
run 000 'step\nreplay bad.trace\ntrace'
expect 'unknown Rabbit rule'
expect '::Event()'
test "$(echo "$output" | grep -c '::Event()')" -eq 2
sed "s/'1'/'2'/" tests/communication.json > mismatch.json
run 010 'step\nreplay mismatch.json\nlocals'
expect 'incompatible state'
expect 'v = 1'
run 020 'break stuck\ncontinue\ncontinue'
expect 'Stuck breakpoint at P1'
expect 'Stuck breakpoint at P2'
run 051 'break event K\nreplay tests/attack.json\ncontinue'
expect '::K(42)'
expect 'Event breakpoint after'
expect '::Invalid()'
