# Row 3 (L_15, core statistics) at n = $1: level-5 lines (exact) -> p15lr lifts to 25 -> exact check -> lifts to 125
# -> exact check.  Uses the two relations mod 5 (lr_jobs.py).  Idempotent; writes z${n}core/lr.done.
cd "$(dirname "$0")"
n=$1; K=${2:-8}; z=z${n}core
check(){ # dump M candfile out: exact check in batches of 4000
  rm -f $4; split -l 4000 $3 $3.part_
  for p in $3.part_*; do ./p15check d${n}core.bin $2 $p >> $4 2>> $z/check$2.log; rm -f $p; done; touch $4; }
for M in 25 125; do
  if [ $M = 25 ]; then src=$z/lines5_exact.txt; else src=$z/lr_cand25_exact.txt; fi
  mkdir -p l${n}core_$M
  rm -f $z/lr${M}_*.jobs
  python3 lr_jobs.py $src $n $M $K $z/lr$M > $z/lr$M.info 2>&1
  for j in $z/lr${M}_*.jobs; do [ -e "$j" ] || continue; [ -s $j.done ] || { ./p15lr d${n}core.bin $M $j > $j.tmp && mv $j.tmp $j.done; }; done
  cat /dev/null l${n}core_$M/*.txt > $z/lr_cand$M.txt 2>/dev/null
  [ -e $z/lr_cand${M}_exact.txt ] || check $n $M $z/lr_cand$M.txt $z/lr_cand${M}_exact.txt
  echo "M=$M: $(wc -l < $z/lr_cand$M.txt) candidates, $(grep -c ' EQUI' $z/lr_cand${M}_exact.txt) equidistributed" >> $z/lr.summary
done
echo LR DONE > $z/lr.done
