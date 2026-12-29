#!/bin/zsh
# Diagnostica facoltativa (tempi e numero di zeri per retta): il certificato vero è cert25cnt (gen_c25.py).
# Riga 12, L15 in Lean: zeri di livello 25 per retta (stesso calcolo di cert25line), riprendibile.
# Uso: run_zeros25.sh <n>   (una retta alla volta: ~8 GB di RAM per la FFT di 5^12)
# Uscite: zeros25_<n>.txt (i,b), zeros25_<n>.done (rette finite), zeros25_<n>.log
n=$1
D=${0:a:h}
E=$D/../../lean-l15/.lake/build/bin/zeros25
N=$(wc -l < $D/lines25_$n.txt)
touch $D/zeros25_$n.done
for ((i = 0; i < N; i++)); do
  grep -qx "$i" $D/zeros25_$n.done && continue
  # una retta interrotta a metà può aver scritto zeri parziali: si tolgono prima di rifarla
  grep -v "^$i," $D/zeros25_$n.txt > $D/zeros25_$n.tmp 2>/dev/null; mv -f $D/zeros25_$n.tmp $D/zeros25_$n.txt
  $E $n $D/lines25_$n.txt $i $((i + 1)) $D/zeros25_$n.txt >> $D/zeros25_$n.log 2>&1 && echo $i >> $D/zeros25_$n.done
done
echo "fine n=$n" >> $D/zeros25_$n.log
