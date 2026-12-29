"""Riga 7, giro 79: controllo di Pi/PropAB.lean (cellEquiv) su tutte le partizioni di n = 25K + 24.
Cella: toolkit ctk.garvan25 (implementazione indipendente di Garvan 2001, Thm 3.4). Mappa del Lean:
5∤w: λ ↦ (θ_i⁻¹ κ, Q), i = 2a mod 5;  5|w: λ ↦ (θ_j⁻¹ θ_i⁻¹ κ, Q), j = 2(b − e_i) mod 5, e = (0,4,2,3,1).
Si controlla, per ogni cella: immagini distinte (iniettiva), immagine = A_b ⊔ B enumerati a parte (suriettiva),
e A_b uguale per i cinque a. Controllo negativo: con e = 0 la mappa della parte B non è iniettiva."""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, sys.argv[2])
import ctk
from content_check import parts
from fractions import Fraction
def size2(c):
    c1,c2,c3,c4=c; return 5*((c1+c2+c3+c4)**2+c1*c1+c2*c2+c3*c3+c4*c4)+2*(c1+2*c2+3*c3+4*c4)
crank=lambda c: 4*(-(sum(c)))+c[0]+c[2]+4*c[3]
def thinv(i,n):
    n1,n2,n3,n4=n
    T={0:((-n1+n2+n3-n4+1),(-2*n1-n2-2*n3),(2*n1+2*n2+n4-1),(-2*n2-n3-2*n4-3)),
       1:((-2*n2-n3-2*n4),(n1+2*n3+2*n4+1),(-n1+n2+n3-n4-1),(-2*n1-n2-2*n3-2)),
       2:((-2*n1-n2-2*n3+1),(2*n1+2*n2+n4),(-2*n2-n3-2*n4-2),(n1+2*n3+2*n4-1)),
       3:((n1+2*n3+2*n4+2),(-n1+n2+n3-n4),(-2*n1-n2-2*n3-1),(2*n1+2*n2+n4-2)),
       4:((2*n1+2*n2+n4+1),(-2*n2-n3-2*n4-1),(n1+2*n3+2*n4),(-n1+n2+n3-n4-2))}[i]
    assert all(x % 5 == 0 for x in T), (i, n)
    return tuple(x//5 for x in T)
E=(0,4,2,3,1)
def abacus(lam):
    m=max(1,(len(lam)+4)//5); B=5*m; l=list(lam)+[0]*(B-len(lam))
    beads=[l[i]+B-1-i for i in range(B)]
    ch=tuple(sum(1 for b in beads if b%5==a)-m for a in range(5))
    Q=[]
    for a in range(5):
        lv=sorted((b//5 for b in beads if b%5==a), reverse=True)
        d=len(lv); q=tuple(x-(d-1-k) for k,x in enumerate(lv)); Q.append(tuple(x for x in q if x>0))
    return ch[1:], tuple(Q)
def vecs(s):
    Bd=int((2*s)**0.5)+3
    return [c for c in itertools.product(range(-Bd,Bd+1),repeat=4) if size2(c)==2*s]
def tuples(tot):
    if tot<0: return []
    out=[]
    def rec(k,rem,acc):
        if k==5:
            if rem==0: out.append(tuple(acc))
            return
        for t in range(rem+1):
            for p in parts(t): rec(k+1,rem-t,acc+[p])
    rec(0,tot,[]); return out
def run(Kk, eT):
    n=25*Kk+24; N=5*Kk+4; M=Kk
    img=defaultdict(list)
    for lam in parts(n):
        a,b=ctk.garvan25(list(lam)); c,Q=abacus(lam); w=sum(map(sum,Q))
        i=(2*a)%5
        assert (crank(c)-3*i)%5==0
        if w%5:
            img[(a,b,'A')].append((thinv(i,c),Q))
        else:
            j=(2*(b-eT[i]))%5
            c1=thinv(i,c)
            if (crank(c1)-3*j)%5: return None
            img[(a,b,'B')].append((thinv(j,c1),Q))
    # A_b, B enumerated
    Aset=defaultdict(set); Bset=set()
    for s in range(N+1):
        V=vecs(s)
        for Q in tuples(N-s):
            q=sum(map(sum,Q))
            if q%5: 
                bb=sum(k*sum(Q[k]) for k in range(5))%5
                for v in V: Aset[bb].add((v,Q))
    for s in range(M+1):
        V=vecs(s)
        for Q in tuples(5*(M-s)):
            for v in V: Bset.add((v,Q))
    ok=True; inj=True
    for a in range(5):
        for b in range(5):
            LA=img[(a,b,'A')]; LB=img[(a,b,'B')]
            inj &= len(set(LA))==len(LA) and len(set(LB))==len(LB)
            ok &= set(LA)==Aset[b] and set(LB)==Bset
    return n, inj, ok, [len(Aset[b]) for b in range(5)], len(Bset)
for Kk in map(int, sys.argv[1].split(',')):
    r=run(Kk,E)
    print(f"n={r[0]}: iniettiva su ogni cella {r[1]}; immagine = A_b ⊔ B su ogni cella {r[2]}; |A_b| = {r[3]}, |B| = {r[4]}")
r=run(0,(0,0,0,0,0)); print("controllo negativo (e = 0) a n = 24:", "la mappa B esce dalle classi di crank (rifiutata)" if r is None else f"inj {r[1]} ok {r[2]}")
