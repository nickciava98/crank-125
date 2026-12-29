"""Riga 7, Lemma A: diagonalizzazione 8(|κ|+1) = U² + 5v² + 2w₁² + 2w₂² con U = 5u+2, u = s+t, v = s−t (= c1+c4−c2−c3),
w = (2+i)z − (1+i), z = d+ei, d = c1−c4, e = c2−c3. (i) controlla l'identità sui 5-nuclei; (ii) scrive
A_{α,r} = Σ_{j mod 4} V_{α,j} · M_{r,j}, V_{α,j} = Σ_{v≡j (4)} ω^{αv} q^{5v²/8} (lo α sta solo qui), M_{r,j} serie
α-indipendente; stampa le M_{r,j} (esponenti in q^{1/8})."""
import itertools, sys
from collections import defaultdict
N=int(sys.argv[1]) if len(sys.argv)>1 else 60
R=1
while 5*(R-1)**2/4 <= N+20: R+=1
bad=0
M=defaultdict(lambda: defaultdict(int))   # (r,j) -> {8*exp_without_v : count}
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=(-sum(c),)+c
    k=sum(5*x*x for x in cc)//2+sum(i*x for i,x in enumerate(cc))
    if k>N: continue
    c0,c1,c2,c3,c4=cc
    s,t,d,e=c1+c4,c2+c3,c1-c4,c2-c3
    u,v=s+t,s-t
    U=5*u+2; w1=2*d-e-1; w2=d+2*e-1      # (2+i)(d+ei) − (1+i)
    if U*U+5*v*v+2*w1*w1+2*w2*w2!=8*(k+1): bad+=1
    r=(c1+2*c2+3*c3+4*c4)%5
    M[(r,v%4)][U*U+2*w1*w1+2*w2*w2-8]+=0    # placeholder
print('identità 8(|κ|+1) = U²+5v²+2w₁²+2w₂²: errori',bad)
# M_{r,j}: per ogni classe, somma su (u,d,e) compatibili con un v fissato della classe; la compatibilità dipende da v mod 4
for r in range(5):
    for j in range(4):
        ser=defaultdict(int)
        v=j   # rappresentante; i vincoli dipendono solo da v mod 4 (controllato sotto con v=j+4)
        for vv in (j,j+4):
            loc=defaultdict(int)
            for u in range(-2*R,2*R+1):
                if (u-vv)%2: continue
                s=(u+vv)//2; t=(u-vv)//2
                for d in range(-2*R-1,2*R+2):
                    if (d-s)%2: continue
                    for e in range(-2*R-1,2*R+2):
                        if (e-t)%2 or (d+2*e-r)%5: continue
                        U=5*u+2; w1=2*d-e-1; w2=d+2*e-1
                        ex=U*U+2*w1*w1+2*w2*w2-8
                        if ex<=8*N: loc[ex]+=1
            if vv==j: ser=loc
            else: assert all(loc[k]==ser[k] for k in set(loc)|set(ser) if k<=8*N-200), (r,j)
        ks=sorted(ser)[:8]
        print(f'r={r} j={j}: 8·esp ≡ {sorted(set(k%40 for k in ser))} (mod 40); primi termini',[(k,ser[k]) for k in ks])
