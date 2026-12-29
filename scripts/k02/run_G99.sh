#!/bin/bash
# RF-003: Teorema G at n = 99 (levels 5, 25 with k06_hier, level 125 with k11b in 3 parts).
cd "$(dirname "$0")"
python3 k06_hier.py 99 > k06_out_99 2>&1
for p in 0 1 2; do python3 k11b_level125.py 99 $p 3 > k11b_out_99_p$p 2>&1 & done
wait
echo "G99 done"
