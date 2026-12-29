# Second worker for pipe_lr.sh 124: the same jobs files from the end; pipe_lr.sh skips jobs with a .done file.
cd "$(dirname "$0")"
for j in $(ls z124core/lr25_*.jobs | sort -r); do
  [ -e $j.done ] || [ -e $j.tmp ] && continue
  ./p15lr d124core.bin 25 $j > $j.tmp2 && mv $j.tmp2 $j.done
done
