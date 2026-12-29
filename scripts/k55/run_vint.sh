#!/bin/zsh
# esegue kstabc2.py su ogni V intermedio di vint_list.txt, 3 alla volta
cd "${0:a:h}/.."
grep -v '^#' k55/vint_list.txt | awk -F'|' '{print NR"|"$0}' | while IFS='|' read i name con filt orb; do
  echo "$i $name $con $filt"
done > k55/vint_jobs.txt
cat k55/vint_jobs.txt | xargs -P 3 -L 1 zsh -c 'n=$(echo $2 | wc -c); nb=$(echo "$3" | cut -d";" -f1 | tr "," "\n" | wc -l | tr -d " "); nice -n 5 uv run -q --with numpy --with sympy python k55/kstabc2.py $nb "$3" "$1_$2" $4 > k55/vint_$1_$2_out 2>&1' _
echo FINE > k55/vint_done
