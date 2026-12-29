"""Riga 7: 8(|κ|+1) = U² + 5v² + A² + B², U = 5(c1+c2+c3+c4)+2, v = c1+c4−c2−c3, A = w1+w2, B = w1−w2
(w1 = 2d−e−1, w2 = d+2e−1, d = c1−c4, e = c2−c3). Calcola l'immagine S (mod 40 in ogni coordinata) delle cariche e la
classe r = Σ i cᵢ mod 5 come funzione delle coordinate nuove; stampa la struttura di S_r."""
from collections import defaultdict
import itertools
img=defaultdict(set); rfun={}
for c in itertools.product(range(-6,7),repeat=4):
    c1,c2,c3,c4=c; d,e=c1-c4,c2-c3
    U=5*(c1+c2+c3+c4)+2; v=c1+c4-c2-c3; w1=2*d-e-1; w2=d+2*e-1; A=w1+w2; B=w1-w2
    r=(c1+2*c2+3*c3+4*c4)%5
    key=(U%40,v%40,A%40,B%40)
    if key in rfun: assert rfun[key]==r
    rfun[key]=r
    img[r].add(key)
for r in range(5):
    S=img[r]
    print(f'r={r}: {len(S)} classi mod 40 su 40⁴;',
          'U mod 10:',sorted({k[0]%10 for k in S}),' A mod 5:',sorted({k[2]%5 for k in S}),' B mod 5:',sorted({k[3]%5 for k in S}),
          ' v mod 5:',sorted({k[1]%5 for k in S}))
# reticolo: differenze di elementi di S_0
S=sorted(img[0]); base=S[0]
diffs={tuple((a-b)%40 for a,b in zip(x,base)) for x in S}
# controlla chiusura per somma (è un reticolo mod 40?)
closed=all(tuple((a+b)%40 for a,b in zip(x,y)) in diffs for x in list(diffs)[:200] for y in list(diffs)[:200])
print('S_0 − s₀ chiuso per somma (coset di un reticolo):',closed, ' indice in (ℤ/40)⁴:', 40**4//len(diffs))
# condizioni di parità congiunte
par=sorted({(k[0]%4,k[1]%4,k[2]%4,k[3]%4) for k in img[0]})
print('residui mod 4 (U,v,A,B) in S_0:',par)
