#!/bin/sh
# RN-002 (adversarial review, giro 65): conteggio completo delle 125 classi su tutte le partizioni di 124 con la regola riscritta.
set -e
time python3 ../../../scripts/k72_verifica/regola/crank125_new.py enum 124 /tmp/enum124.bin --procs 8
python3 -c "
import numpy as np
a=np.memmap('/tmp/enum124.bin',dtype=np.uint8,mode='r'); c=np.bincount(a,minlength=125)
print('n=124: partizioni',int(a.size),'classi',int((c>0).sum()),'taglie',sorted(set(c.tolist())),'p(124)/125 =',2841940500//125)
for v in range(125): print(v//25,(v//5)%5,v%5,int(c[v]))
"
rm -f /tmp/enum124.bin
