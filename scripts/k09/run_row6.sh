#!/bin/bash
# Row 6: Pi(3,5) at n = 2301 (7^4, modulus 343) and n = 2474 (5^5, modulus 3125), 20 parts each, after the s = 6 runs.
cd "$(dirname "$0")"; mkdir -p out_c
until grep -q "s6 rev done" ../k17/out6r_runner.log 2>/dev/null; do sleep 60; done
CPUF=${CPUS_FILE:-cpu-share}
for job in "7 4 2301" "5 5 2474"; do
  set -- $job
  for p in $(seq 0 19); do
    grep -q "^done" out_c/N$3_p$p 2>/dev/null && continue
    while true; do
      J=$(cat "$CPUF" 2>/dev/null || echo 10); RUN=$(pgrep -f "k09c_part.py" | wc -l)
      [ "$RUN" -lt "$J" ] && break; sleep 30
    done
    python3 k09c_part.py $1 $2 $3 3 5 $p 20 > out_c/N$3_p$p 2>&1 &
    sleep 1
  done
done
wait
echo "row6 done"
