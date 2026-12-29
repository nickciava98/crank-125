#!/bin/zsh
# Riga 12, L15 in Lean (versione 2: FinalN solo se tutti i gruppi hanno exit 0, adversarial review RN-003 del giro 70): compila i certificati di gruppo L15/C25N<n>G<g>.lean (native_decide di cert25cnt), poi
# L15/FinalN<n>.lean. Riprendibile: un gruppo chiuso con exit 0 in c25_<n>_done.log non si rifà.
# Uso: run_c25v2.sh <n> <lavoratori>   (RAM con K = 4: 13,7 GB misurati per lavoratore nelle forme cert25cnt e cert25cntF;
# 13,8 GB anche in cert25cntG, misurati su G5 a 99). Dopo un'interruzione: rm c25_<n>_claims/*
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
ok=$(grep -c " exit 0 " $D/c25_${n}_done.log)
if (( ok == G )); then
  $LAKE build L15.FinalN$n >> $D/c25_${n}_run.log 2>&1 && echo "FinalN$n OK $(date)" >> $D/c25_${n}_run.log
else
  echo "FinalN$n non lanciato: $ok gruppi con exit 0 su $G; falliti: $(grep -v " exit 0 " $D/c25_${n}_done.log | tr "\n" " ")" >> $D/c25_${n}_run.log
fi
echo "fine $(date)" >> $D/c25_${n}_run.log
