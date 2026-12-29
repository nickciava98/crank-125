#!/bin/zsh
# Row 6, G for 121 at level 11 (resumable: finished slices are skipped).
cd "$(dirname "$0")"
python3 g11.py 11 116 3 ${1:-6} >> g11_11_116.log 2>&1
python3 agg.py 11 116 > agg_11_116_out 2>&1
