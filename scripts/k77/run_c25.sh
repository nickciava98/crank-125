#!/bin/zsh
# Riga 12, L15 in Lean: compila i certificati di gruppo L15/C25N<n>G<g>.lean (native_decide di cert25cnt), poi
# L15/FinalN<n>.lean. Riprendibile: un gruppo chiuso con exit 0 in c25_<n>_done.log non si rifà.
# Uso: run_c25.sh <n> <lavoratori>   (RAM con K = 4: ≈ 14 GB per lavoratore nella forma originale, ≈ 10 GB nella
# forma veloce cert25cntF, gruppi da G2 a 99 e tutti a 124). Dopo un'interruzione: rm c25_<n>_claims/*
n=$1; W=${2:-1}
D=${0:a:h}; LN=$D/../../lean-l15; LAKE=lake
mkdir -p $D/c25_${n}_claims $D/c25_${n}_logs
G=$(ls $LN/L15/C25N${n}G*.lean | wc -l)
echo "partenza $(date): n=$n gruppi $G lavoratori $W" >> $D/c25_${n}_run.log
cd $LN
$LAKE build L15.Final2 L15.Fast25 L15.Data$n >> $D/c25_${n}_run.log 2>&1
worker() {
  for ((g = 0; g < G; g++)); do
    grep -q "^G$g exit 0 " $D/c25_${n}_done.log 2>/dev/null && continue
    ( set -o noclobber; echo $1 > $D/c25_${n}_claims/G$g ) 2>/dev/null || continue
    t0=$(date +%s)
    nice -n 5 /usr/bin/time -l $LAKE build L15.C25N${n}G$g > $D/c25_${n}_logs/G$g.log 2>&1
    echo "G$g exit $? $(( $(date +%s) - t0 ))s $(date '+%d/%m %H:%M')" >> $D/c25_${n}_done.log
  done
}
for i in $(seq 1 $W); do worker $i & done
wait
$LAKE build L15.FinalN$n >> $D/c25_${n}_run.log 2>&1 && echo "FinalN$n OK $(date)" >> $D/c25_${n}_run.log
echo "fine $(date)" >> $D/c25_${n}_run.log
