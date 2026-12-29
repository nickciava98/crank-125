"""Riga 7, giro 79: controllo di Pi/Garvan33.lean.
(1) sui vettori c (size2 c = 2n, n = 25m+24, m <= 3): ognuna delle 25 classi (crankC mod 5, c2 mod 5) ha a5(m) elementi;
(2) sui 5-nuclei veri di n = 24, 49, 74 (partizioni senza uncini multipli di 5): la cella garvan25 del toolkit
    (implementazione indipendente da Garvan 2001, Thm 3.4) prende ogni valore a5(m) volte;
controllo negativo: (crankC, c1) al posto di (crankC, c2) non è equidistribuita."""
import sys, itertools
from collections import Counter
sys.path.insert(0, sys.argv[1])
import ctk
from content_check import parts
def size2(c):
    c1,c2,c3,c4=c; return 5*((c1+c2+c3+c4)**2+c1*c1+c2*c2+c3*c3+c4*c4)+2*(c1+2*c2+3*c3+4*c4)
crank=lambda c: 4*(-(sum(c)))+c[0]+c[2]+4*c[3]
def vecs(n):
    B=int((2*n)**0.5)+3
    return [c for c in itertools.product(range(-B,B+1),repeat=4) if size2(c)==2*n]
out=[]
for m in range(4):
    V=vecs(25*m+24); a=len(vecs(m))
    C=Counter((crank(c)%5,c[1]%5) for c in V); N=Counter((crank(c)%5,c[0]%5) for c in V)
    out.append(f"(1) m={m}: |V(25m+24)|={len(V)}, a5(m)={a}, 25 classi tutte = a5(m): {len(C)==25 and set(C.values())=={a}}; negativo (crank,c1) uguale: {len(N)==25 and set(N.values())=={a}}")
def hooks_ok(lam):
    conj=[sum(1 for x in lam if x>j) for j in range(lam[0])] if lam else []
    return all((lam[i]-j)+(conj[j]-i)-1 not in (5,10,15,20,25,30,35,40,45,50,55,60,65,70,75) for i in range(len(lam)) for j in range(lam[i]))
for n,m in ((24,0),(49,1),(74,2)):
    cores=[lam for lam in parts(n) if hooks_ok(lam)]
    C=Counter(ctk.garvan25(list(lam)) for lam in cores)
    out.append(f"(2) n={n}: {len(cores)} 5-nuclei, celle di garvan25 {len(C)}, valori {sorted(set(C.values()))}")
print("\n".join(out))
