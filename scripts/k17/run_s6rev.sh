#!/bin/bash
# s = 6 search at n = 124 in 200 resumable parts; a part is done when its file has the "totals" line.
# Concurrency: the core share in $CPUS_FILE (default 10), re-read before each part.
cd "$(dirname "$0")"; mkdir -p out6r
until grep -q "s6 done" out6_runner.log 2>/dev/null; do sleep 60; done
CPUF=${CPUS_FILE:-cpu-share}
# s = 5 read from the right first (10 parts, all at once)
mkdir -p out5r
for p in $(seq 0 9); do
  grep -q "^totals" out5r/p$p 2>/dev/null || K17_PRE=1 K17_REV=1 ./autopre search 124 5 $p 10 > out5r/p$p 2> out5r/p$p.log &
done
wait
for p in $(seq 0 199); do
  grep -q "^totals" out6r/p$p 2>/dev/null && continue
  while true; do
    J=$(cat "$CPUF" 2>/dev/null || echo 10); RUN=$(pgrep -f "autopre search 124 6" | wc -l)
    [ "$RUN" -lt "$J" ] && break; sleep 20
  done
  K17_PRE=1 K17_REV=1 ./autopre search 124 6 $p 200 > out6r/p$p 2> out6r/p$p.log &
  sleep 1
done
wait
echo "s6 rev done"
