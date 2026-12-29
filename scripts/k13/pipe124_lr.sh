cd "$(dirname "$0")"
while kill -0 37409 2>/dev/null; do sleep 30; done
[ -s z124core/lines5_exact.txt ] || { python3 lines_of.py z124core/lev5.txt > z124core/lines5.txt && ./p15check d124core.bin 5 z124core/lines5.txt > z124core/lines5_exact.tmp 2> z124core/check5.log && mv z124core/lines5_exact.tmp z124core/lines5_exact.txt; }
sh pipe_lr.sh 124 8
