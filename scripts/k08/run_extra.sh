for n in 124 249 374; do
  for s in 1 2; do
    python3 k08_search3.py $n $s 0 1 > k08_out_${n}_fw_s$s 2>&1
    K08_REV=1 python3 k08_search3.py $n $s 0 1 > k08_out_${n}_rev_s$s 2>&1
  done
done
