#!/bin/bash
# Row 10 at 125: CASE[s mod 5] o LIN in (Z/5)^3, data (r, w) at n = 99, 124, 224 (3 processes), then data (r, m) at
# n = 124 pieces 0..4 (5 processes); after the row-6 runs, inside the core share.
cd "$(dirname "$0")"; mkdir -p out_pl
until grep -q "row6 done" ../scripts/k09/run_row6.log 2>/dev/null; do sleep 60; done
for n in 99 124 224; do python3 run_pl.py 5 3 rw $n > out_pl/rw_k3_$n 2>&1 & done
wait
for p in 0 1 2 3 4; do python3 run_pl.py 5 3 rm piece=$p 124 > out_pl/rm_k3_124_p$p 2>&1 & done
wait
echo "row10 done"
