#!/bin/zsh
# terza tornata: i V intermedi non ancora finiti, con kstabc3 (BFS vettorizzata), 4 alla volta
cd "${0:a:h}/.."
cat k55/vint_todo.txt | xargs -P 4 -L 1 zsh -c 'nb=$(echo "$3" | cut -d";" -f1 | tr "," "\n" | wc -l | tr -d " "); nice -n 5 uv run -q --with numpy --with sympy python k55/kstabc3.py $nb "$3" "$1_$2" $4 > k55/vint_$1_$2_out 2>&1' _
echo FINE > k55/vint3_done
