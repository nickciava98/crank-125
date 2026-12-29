#!/bin/zsh
# Riga 12: esito delle 250 parti A6 (F000..F049, P000..P199). Stampa le parti senza "exit 0" e le parti fallite.
D=${0:a:h}
ok=0; miss=()
for p in $(seq -f F%03g 0 49) $(seq -f P%03g 0 199); do
  if grep -q "^$p exit 0 " $D/a6_done.log 2>/dev/null; then ok=$((ok+1)); else miss+=$p; fi
done
echo "parti chiuse con exit 0: $ok / 250"
grep -v " exit 0 " $D/a6_done.log 2>/dev/null | sed 's/^/FALLITA: /'
(( ${#miss} > 0 )) && echo "mancanti: ${miss[*]}"
(( ok == 250 )) && echo "TUTTE: ora cd ../../lean && lake build Crank.K125.A6Cert && lake env lean Crank/K125/AxiomsA6.lean"
