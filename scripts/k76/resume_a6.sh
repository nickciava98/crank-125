#!/bin/zsh
# Riga 12: riprende le parti A6 dopo un'interruzione. Si rifiuta se un run_a6.sh è vivo; toglie solo i claim delle
# parti senza riga di esito in a6_done.log; poi lancia run_a6.sh con N lavoratori (default 9).
D=${0:a:h}
if pgrep -f "k76/run_a6.sh" > /dev/null; then echo "run_a6.sh è ancora vivo: niente ripresa"; exit 1; fi
for f in $D/a6_claims/*(N); do
  p=${f:t}
  grep -q "^$p exit " $D/a6_done.log 2>/dev/null || rm -f $f
done
for f in $D/a6_claims/*(N); do
  p=${f:t}
  grep -q "^$p exit 0 " $D/a6_done.log || rm -f $f
done
nohup $D/run_a6.sh ${1:-9} > /dev/null 2>&1 &
echo "ripreso con ${1:-9} lavoratori"
