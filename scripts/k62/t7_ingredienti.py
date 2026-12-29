"""k62 (riga 6, esplorazione): gli ingredienti del Teorema C125 per t = 7 e 11.
(a) Σ_{t-nuclei di taglia s} ω^{α Σ i² c_i} = 0 per s ≡ −(t²−1)/24 (mod t)?  (b) momento secondo sulle collane di una
taglia (t-uple a minimo nullo, Σ i m_i ≡ 0, Σ m = k): eccesso rispetto all'uniforme."""
import sys, itertools, cmath
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
for t in (7, 11):
    w = cmath.exp(2j*cmath.pi/t); N = 120 if t == 7 else 60
    target = (-(t*t-1)//24) % t
    cs = cores_upto(t, N)
    for al in (1, 2):
        A = [0]*(N+1)
        for s, c in cs: A[s] += w**(al*sum(i*i*c[i] for i in range(t)) % t)
        zr = [r for r in range(t) if all(abs(A[s]) < 1e-8 for s in range(r, N+1, t))]
        print(f"t={t} α={al}: classi di taglia con somma nulla: {zr} (bersaglio di GKS {target})")
    for k in range(1, 9 if t == 7 else 5):
        if k % t == 0: continue
        d = [0]*t
        for m in itertools.product(range(k+1), repeat=t-1):
            if sum(m) > k: continue
            v = (k-sum(m),)+m
            if min(v) or sum(i*v[i] for i in range(t)) % t: continue
            d[sum(i*i*v[i] for i in range(t)) % t] += 1
        print(f"  t={t} k={k}: {d}")
