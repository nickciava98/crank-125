#!/bin/bash
# s = 6 search at n = 124 in 200 resumable parts; a part is done when its file has the "totals" line.
# Concurrency: the core share in $CPUS_FILE (default 10), re-read before each part.
cd "$(dirname "$0")"; mkdir -p out6
CPUF=${CPUS_FILE:-cpu-share}
for p in $(seq 0 199); do
  grep -q "^totals" out6/p$p 2>/dev/null && continue
  while true; do
    J=$(cat "$CPUF" 2>/dev/null || echo 10); RUN=$(pgrep -f "autopre search 124 6" | wc -l)
    [ "$RUN" -lt "$J" ] && break; sleep 20
  done
  K17_PRE=1 ./autopre search 124 6 $p 200 > out6/p$p 2> out6/p$p.log &
  sleep 1
done
wait
echo "s6 done"
