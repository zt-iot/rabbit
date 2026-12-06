#!/bin/bash
# Run Tamarin on the Cam-Image models in the configurations of the paper's tables:
#   Original     uncompressed.nosublemmas   default and parameterized models
#   +Compressed  compressed.nosublemmas     default and parameterized models
#   +Sub-lemmas  compressed.sublemmas       default and parameterized models
#   +Assume      compressed.sublemmas       dyncheck models
# All 16 models: 8 x 7 + 8 x 3 = 80 Tamarin runs.  Then writes ../results.tex (all experiments).
# Usage: [TIMEOUT=60] [CORES=4] [MEM=GB] ./evaluate.sh [rabbit/MODEL.rab ...]   (see ../common.sh)

cd "$(dirname "$0")" || exit 1
source ../common.sh
[[ $# -gt 0 ]] || set -- rabbit/default*.rab rabbit/parameterized*.rab rabbit/dyncheck*.rab
for rab in "$@"; do
  model=$(basename "$rab" .rab)
  if [[ $model == *dyncheck* ]]; then
    verify "$model" compressed.sublemmas
  else
    for config in uncompressed.nosublemmas compressed.nosublemmas compressed.sublemmas; do
      verify "$model" $config
    done
  fi
done
python3 ../summarize.py
