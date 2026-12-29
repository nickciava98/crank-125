#!/bin/zsh
# seconda tornata: i V intermedi che la riduzione per AGL(1,5) intero aveva fuso (solo x -> a x conserva mu' = 0)
cd "${0:a:h}/.."
while [ ! -f k55/vint_done ]; do sleep 30; done
cat k55/vint_jobs2.txt | xargs -P 3 -L 1 zsh -c 'nb=$(echo "$3" | cut -d";" -f1 | tr "," "\n" | wc -l | tr -d " "); nice -n 5 uv run -q --with numpy --with sympy python k55/kstabc2.py $nb "$3" "$1_$2" $4 > k55/vint_$1_$2_out 2>&1' _
echo FINE > k55/vint2_done
