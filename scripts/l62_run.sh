#!/bin/zsh
P=python3
for k in 0 1 2 3 4 5 6; do for c in n D; do $P l62_J2s_k0.py 7 1500 $c $k & done; done; wait
for k in 0 1 2 3 4 5 6 7 8 9 10; do $P l62_J2s_k0.py 11 2000 n $k & ; $P l62_J2s_k0.py 11 2000 D $k & ; if (( k % 2 == 1 )); then wait; fi; done; wait
$P l62_J2s_k0.py 7 1500 n 3 x; $P l62_J2s_k0.py 11 2000 n 5 x
