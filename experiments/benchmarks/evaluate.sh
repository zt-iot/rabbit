#!/bin/bash
# Run Tamarin on the generated benchmarks in four configurations; compressed-nocancel
# compresses without cancelling structure facts.  13 models x 9 = 117 Tamarin runs.
# Then writes ../results.tex (all experiments).
# Usage: [TIMEOUT=60] [CORES=4] [MEM=GB] ./evaluate.sh [rabbit/MODEL.rab ...]   (see ../common.sh)

cd "$(dirname "$0")" || exit 1
source ../common.sh
[[ $# -gt 0 ]] || set -- rabbit/loops*.rab
for rab in "$@"; do
  for config in uncompressed.nosublemmas compressed-nocancel.nosublemmas compressed.nosublemmas \
                compressed.sublemmas; do
    verify "$(basename "$rab" .rab)" $config
  done
done
python3 ../summarize.py
