# Punto 2, esplorazione: J(orbita) = lambda0 meno r_t celle dalla prima riga, lambda0 nell'orbita di beta con
# lambda_1 - lambda_2 >= r_t. Si contano le orbite di P_n senza un tale elemento.
import sys
sys.path.insert(0, '../ramo-C')
from c1_gks import GKS, parts  # noqa: E402

t = int(sys.argv[1]); n = int(sys.argv[2])
r = {7: 5, 11: 6}[t]
G = GKS(t, r)
seen = set(); orbits = 0; bad = 0; badex = None
for lam in parts(n):
    if lam in seen:
        continue
    o = [lam]; x = G.beta(lam)
    while x != lam:
        o.append(x); x = G.beta(x)
    seen.update(o); orbits += 1
    gap = lambda p: p[0] - (p[1] if len(p) > 1 else 0)
    if not any(gap(p) >= r for p in o):
        bad += 1
        if badex is None: badex = o
print('t =', t, 'n =', n, 'orbite', orbits, 'senza elemento con lambda1 - lambda2 >=', r, ':', bad)
print('esempio:', badex)
