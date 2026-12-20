#!/bin/sh
set -eu

interpreter=$1
simple=../../examples/000_simplest.rab
multi=scheduler.rab
blocked=../../examples/142_structure_fetch_after_delete.rab
loop=../../examples/021_pingpong_loop.rab

check_run() {
    expected=$1
    shift
    status=0
    "$interpreter" "$@" >events.txt 2>status.txt || status=$?
    if [ "$status" != "$expected" ] || [ ! -s status.txt ]; then
        echo "Expected exit $expected and a diagnostic, got $status for $*" >&2
        cat events.txt status.txt >&2
        exit 1
    fi
}

check_run 0 "$simple"
diff -u - events.txt <<'EOF'
P1 ::Event()
P1 ::Event2()
EOF

# Finishing exactly on the last allowed transition still succeeds.
check_run 0 --max-steps 2 "$simple"
diff -u - events.txt <<'EOF'
P1 ::Event()
P1 ::Event2()
EOF
check_run 4 --max-steps 1 "$simple"
echo 'P1 ::Event()' | diff -u - events.txt

check_run 3 "$blocked"
echo 'P1 ::Allocated()' | diff -u - events.txt
grep -iq blocked status.txt

check_run 4 --scheduler=round-robin --max-steps 40 "$loop"
grep -Fq 'P2 ::Valid(#1)' events.txt

check_run 0 --scheduler=round-robin "$multi"
diff -u - events.txt <<'EOF'
P1 ::Alice()
P2 ::Bob()
P1 ::Sent()
P2 ::Received()
P2 ::Valid()
EOF

check_delivery() {
    grep -E '::(Sent|Received|Valid)' events.txt >delivery.txt
    diff -u - delivery.txt <<'EOF'
P1 ::Sent()
P2 ::Received()
P2 ::Valid()
EOF
}

check_run 0 "$multi"
check_delivery

# Exercise both initial choices without depending on a particular PRNG.
: >first.txt
for seed in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    check_run 0 --seed "$seed" "$multi"
    check_delivery
    head -n 1 events.txt >>first.txt
    cp events.txt seeded.txt
    check_run 0 --scheduler=random --seed "$seed" "$multi"
    diff -u seeded.txt events.txt
done
grep -Fxq 'P1 ::Alice()' first.txt
grep -Fxq 'P2 ::Bob()' first.txt

check_run 2 --max-steps invalid "$simple"
check_run 1 missing.rab
check_run 2 --scheduler=unknown "$multi"
check_run 2 --scheduler=round-robin --seed 1 "$multi"

# A finite model distinguishes unlimited execution from the old cutoff.
check_run 4 --max-steps 10000 long_run.rab
(ulimit -t 30; check_run 0 long_run.rab)
grep -Fxq 'P1 ::Done()' events.txt
