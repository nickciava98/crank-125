"""Riga 7, Lemma A: decomposizione s = c1+c4, d = c1−c4, t = c2+c3, e = c2−c3 (c0 = −s−t).
Esponente |κ| = B(s,t) + D(d) + E(e) con B = (5/4)(3s²+4st+3t²) + (5/2)(s+t), D = (5d²−6d)/4, E = (5e²−2e)/4;
peso ω^{α(s−t)} (solo s, t); classe r ≡ d + 2e (mod 5) (solo d, e). Controlla la decomposizione contro la somma diretta
e stampa, per le quattro classi di parità (p, p'), se B_{pp'}^{(α)} è proporzionale a F(ω^α, q⁵)·(serie razionale)."""
import itertools, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 120   # ordine in q (esponenti ×4 internamente)
R=1
while 5*(R-1)**2/4 <= N+40: R+=1
def add(d,k,v,u=1):
    if k not in d: d[k]=[0]*5
    d[k][v%5]+=u
# somma diretta, per classe r e α
ok=True
for alpha in (1,2):
    direct={}
    for c in itertools.product(range(-R,R+1),repeat=4):
        c0=-sum(c); cc=(c0,)+c
        e4=sum(10*x*x+4*i*x for i,x in enumerate(cc))   # 4|κ|
        if e4>4*N: continue
        r=sum(i*x for i,x in enumerate(cc))%5
        add(direct,(r,e4//4),alpha*sum(i*i*x for i,x in enumerate(cc)))
    split={}
    for s in range(-2*R,2*R+1):
        for t in range(-2*R,2*R+1):
            b4=5*(3*s*s+4*s*t+3*t*t)+10*(s+t)
            if b4>4*N+40: continue
            for d in range(-2*R-1,2*R+2):
                if (d-s)%2: continue
                D4=5*d*d-6*d
                if b4+D4>4*N: continue
                for e in range(-2*R-1,2*R+2):
                    if (e-t)%2: continue
                    tot=b4+D4+5*e*e-2*e
                    if tot>4*N: continue
                    add(split,((d+2*e)%5,tot//4),alpha*(s-t))
    same=all(direct.get(k,[0]*5)==split.get(k,[0]*5) for k in set(direct)|set(split))
    print(f'α={alpha}: decomposizione uguale alla somma diretta fino a q^{N}: {same}')
    ok&=same
print('TUTTO OK' if ok else 'DIFFERENZE')
