"""k70 (giro 64): la forma universale trovata dal run k59 per 121 a livello 11, a = (0,0,1,3,5,2,0,4,8,2,8), è il crank di
GKS per 11: sugli 11-nuclei di taglia 6, 17, 28, 39, gks_crank(κ) ≡ k·(a·c) + costante(taglia) (mod 11) per un k ≠ 0,
con le cariche c in entrambe le convenzioni (cores_upto e abaco)."""
import sys
from collections import Counter
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, gks_crank, abacus
t = 11; a = (0, 0, 1, 3, 5, 2, 0, 4, 8, 2, 8)
rows = []
for s, c in cores_upto(t, 39):
    if s % t != 6: continue
    lam = from_abacus(list(c), [()] * t, t); assert sum(lam) == s
    c2, _ = abacus(lam, t)
    rows.append((s, sum(x * y for x, y in zip(a, c)) % t, sum(x * y for x, y in zip(a, c2)) % t, gks_crank(lam, t) % t))
for conv in (1, 2):
    ks = []
    for k in range(1, t):
        const = {}
        if all(const.setdefault(r[0], (r[3] - k * r[conv]) % t) == (r[3] - k * r[conv]) % t for r in rows): ks.append(k)
    print(f"convenzione {'cores_upto' if conv == 1 else 'abaco'}: gks ≡ k·(a·c) + cost. per k = {ks}")
for s in (6, 17, 28, 39):
    print(f"taglia {s}: {sum(1 for r in rows if r[0] == s)} nuclei, legge di a·c mod 11: {sorted(Counter(r[2] for r in rows if r[0] == s).values())}")
