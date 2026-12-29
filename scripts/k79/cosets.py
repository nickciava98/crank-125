"""Riga 7: classi ammesse (U mod 20, w1 mod 10, w2 mod 10) per ogni (r, j = v mod 4), da (u, d, e) su un periodo.
Stampa le classi e controlla che l'insieme sia un'unione di classi (ogni rappresentante della classe è raggiunto)."""
from collections import defaultdict
cl=defaultdict(set)
for v in range(4):
    for u in range(-40,40):
        if (u-v)%2: continue
        s=(u+v)//2; t=(u-v)//2
        for d in range(-20,20):
            if (d-s)%2: continue
            for e in range(-20,20):
                if (e-t)%2: continue
                r=(d+2*e)%5
                U=5*u+2; w1=2*d-e-1; w2=d+2*e-1
                cl[(r,v)].add((U%20,w1%10,w2%10))
for r in range(5):
    for j in range(4):
        print(f'r={r} j={j}: {len(cl[(r,j)])} classi {sorted(cl[(r,j)])}')
