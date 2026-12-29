# n = 124, row 3 (space L_15, core statistics): level 5, exact check, lifts to 25, exact check.  Idempotent.
cd "$(dirname "$0")"
until grep -q written dump124.log 2>/dev/null; do sleep 30; done
mkdir -p z124core l124core_25
[ -s z124core/lev5.txt.done ] || { ./p15stream d124core.bin 5 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 0 1 2 chunks5.txt 8 z124core/lev5.txt > z124core/lev5.tmp 2> z124core/lev5.log && mv z124core/lev5.tmp z124core/lev5.txt.done; }
[ -s z124core/lines5_exact.txt ] || { python3 lines_of.py z124core/lev5.txt > z124core/lines5.txt && ./p15check d124core.bin 5 z124core/lines5.txt > z124core/lines5_exact.tmp 2> z124core/check5.log && mv z124core/lines5_exact.tmp z124core/lines5_exact.txt; }
python3 lift_jobs.py z124core/lines5_exact.txt 124 2 25 > z124core/nlines.txt
sh lift25_124_0.sh & sh lift25_124_1.sh & wait
cat l124core_25/*.txt > z124core/cand25.txt
[ -s z124core/cand25_exact.txt ] || ./p15check d124core.bin 25 z124core/cand25.txt > z124core/cand25_exact.txt 2> z124core/check25.log
echo PIPELINE124 DONE > z124core/pipeline.done
