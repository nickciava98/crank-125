# n = 99, row 3 (space L_15, core statistics): after the lifts to 25 (lift99_*.sh), exact check of the candidates;
# true survivors mod 25 are lifted to 125 and checked exactly.  Idempotent.
cd "$(dirname "$0")"
until [ $(ls l99core/*.done 2>/dev/null | wc -l) -ge 175 ] && ! pgrep -f "p15lift d99core" >/dev/null; do sleep 30; done
cat l99core/*.txt > z99core/cand25.txt
[ -s z99core/cand25_exact.txt ] || ./p15check d99core.bin 25 z99core/cand25.txt > z99core/cand25_exact.txt 2> z99core/check25.log
grep ' EQUI' z99core/cand25_exact.txt | awk '{print $1}' > z99core/surv25.txt
mkdir -p l99core_125
while read s; do
  v=$(echo $s | tr ',' ' '); set -- $v; j0=0; i=0; for x in "$@"; do if [ $((x % 5)) -ne 0 ]; then j0=$i; break; fi; i=$((i+1)); done
  j1=$(( j0 == 0 ? 1 : 0 )); j2=$(( j0 <= 1 ? 2 : 1 ))
  out=l99core_125/$s.txt
  [ -s $out.done ] || ./p15lift d99core.bin 1073740501 884713899 125 $s $j0 $j1 $j2 $out > $out.done
done < z99core/surv25.txt
cat l99core_125/*.txt > z99core/cand125.txt 2>/dev/null
[ -s z99core/cand125.txt ] && ./p15check d99core.bin 125 z99core/cand125.txt > z99core/cand125_exact.txt 2> z99core/check125.log
echo PIPELINE99 DONE > z99core/pipeline.done
