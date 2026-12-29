#!/bin/zsh
# Riga 12, giro 81: i gruppi L15 a 124 G1–G43 con cert25cntH (FFT a ciclo di coda: una tabella in meno di picco),
# W per volta; poi FinalN124 (G0 viene da run_c25v2.sh) e i suoi assiomi. Riprendibile: un gruppo con exit 0 in
# c25_124_done.log non si rifà. Claim in c25_124h_claims/ (dopo un'interruzione: rm c25_124h_claims/*).
# Uso: run_c25h.sh <lavoratori>
W=${1:-2}
D=${0:a:h}; LN=$D/../../lean-l15; LAKE=lake
mkdir -p $D/c25_124h_claims $D/c25_124_logs
echo "partenza run_c25h $(date): lavoratori $W" >> $D/c25_124_run.log
cd $LN
$LAKE build L15.Fast25c L15.Data124 >> $D/c25_124_run.log 2>&1
worker() {
  for g in $(seq 1 43); do
    grep -q "^G$g exit 0 " $D/c25_124_done.log 2>/dev/null && continue
    ( set -o noclobber; echo $1 > $D/c25_124h_claims/G$g ) 2>/dev/null || continue
    t0=$(date +%s)
    nice -n 5 /usr/bin/time -l $LAKE build L15.C25N124G$g > $D/c25_124_logs/G$g.log 2>&1
    echo "G$g exit $? $(( $(date +%s) - t0 ))s $(date '+%d/%m %H:%M')" >> $D/c25_124_done.log
  done
}
for i in $(seq 1 $W); do worker $i & sleep 60; done
wait
until grep -q "^G0 exit" $D/c25_124_done.log 2>/dev/null; do sleep 300; done
ok=$(grep -c " exit 0 " $D/c25_124_done.log)
if (( ok == 44 )); then
  $LAKE build L15.FinalN124 >> $D/c25_124_run.log 2>&1 && echo "FinalN124 OK $(date)" >> $D/c25_124_run.log && \
    $LAKE env lean L15/AxiomsFinal124.lean > $D/axioms_final124.log 2>&1; echo "AxiomsFinal124 exit $? $(date)" >> $D/c25_124_run.log
else
  echo "FinalN124 (run_c25h) non lanciato: $ok gruppi con exit 0 su 44; falliti: $(grep -v " exit 0 " $D/c25_124_done.log | tr "\n" " ")" >> $D/c25_124_run.log
fi
echo "fine run_c25h $(date)" >> $D/c25_124_run.log
