#!/bin/bash
# Row 6: Pi(3,5) at the first n of the progressions of 625, 1331, 343 (7^4 period), 3125; one process.
cd "$(dirname "$0")"
for a in "5 599" "11 721" "7 2301" "5 2474"; do python3 prod5_big.py $a; done > prod5_big_out 2>&1
echo "all done" >> prod5_big_out
