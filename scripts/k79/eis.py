"""Riga 7: qA_α è eisensteiniana? Per i primi p ≤ N raggruppati per p mod 25, controlla se a(p) = s·p + t (s, t ∈ ℤ[ω]).
a(n) = [q^n] q A_α(q) = Σ_{|κ|+1=n} ω^{αQ(c)}."""
import itertools, sys
from collections import defaultdict
N=int(sys.argv[1]) if len(sys.argv)>1 else 700
alpha=int(sys.argv[2]) if len(sys.argv)>2 else 1
R=1
while 2.5*(R-1)**2 <= N+50: R+=1
a=[[0]*5 for _ in range(N+1)]
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<N: a[sz+1][(alpha*sum(i*i*cc[i] for i in range(5)))%5]+=1
def norm(v): return tuple(v[i]-v[4] for i in range(4))
pr=[p for p in range(2,N+1) if all(p%d for d in range(2,int(p**.5)+1))]
g=defaultdict(list)
for p in pr: g[p%25].append((p,norm(a[p])))
bad=0
for res,l in sorted(g.items()):
    if len(l)<3: continue
    (p1,v1),(p2,v2)=l[0],l[1]
    # s = (v2-v1)/(p2-p1), t = v1 - s p1  (componentwise rationals)
    from fractions import Fraction as Fr
    s=[Fr(v2[i]-v1[i],p2-p1) for i in range(4)]; t=[v1[i]-s[i]*p1 for i in range(4)]
    ok=all(all(v[i]==s[i]*p+t[i] for i in range(4)) for p,v in l)
    bad+= not ok
    print(res, 'lineare' if ok else 'NON lineare', [str(x) for x in s],[str(x) for x in t], len(l))
print('primi in classi non lineari:',bad)
