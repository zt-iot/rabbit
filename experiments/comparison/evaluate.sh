#!/bin/bash
# Compare Rabbit, SAPIC+ with Tamarin, and ProVerif on the Cam-Image model without the file system:
#   Rabbit    rabbit/default.nofile.rab   uncompressed.nosublemmas, compressed.nosublemmas (R, C)
#                                         and compressed.sublemmas (R, C, S)
#   SAPIC+    sapic/default.nofile.spthy  with Tamarin (R, C)
#   ProVerif  the SAPIC+ model exported by Tamarin (-m=proverif), one file per lemma (R, C)
# 7 + 2 + 2 = 11 runs.  Then writes ../results.tex (all experiments).
# Usage: [TIMEOUT=60] [CORES=4] [MEM=GB] ./evaluate.sh   (see ../common.sh)

cd "$(dirname "$0")" || exit 1
command -v proverif > /dev/null || { echo "proverif not found" >&2; exit 1; }
source ../common.sh
for config in uncompressed.nosublemmas compressed.nosublemmas compressed.sublemmas; do
  verify default.nofile $config
done
verify_sapic default.nofile
python3 ../summarize.py
