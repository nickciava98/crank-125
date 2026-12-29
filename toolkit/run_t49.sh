#!/bin/bash
# pieces 2..6 of test_search49 in parallel, within the core share (autopre runs count)
cd "$(dirname "$0")"
for p in 2 3 4 5 6; do
  while true; do
    J=$(cat cpu-share 2>/dev/null || echo 10)
    RUN=$(( $(pgrep -f "autopre search" | wc -l) + $(pgrep -f "test_search49.py" | wc -l) ))
    [ "$RUN" -lt "$J" ] && break; sleep 30
  done
  python3 -u test_search49.py $p > test_search49_out_p$p 2>&1 &
  sleep 2
done
wait
echo "t49 done"
