"""k53: copertura dei nodi del terminale di A0 con mosse prodotto di due isometrie del Teorema B su coppie disgiunte
di componenti rho (passi legati in modo che mu resti fisso). Nodo = (r, s_0..s_4): r = |k'| mod 5 in 0..3,
s_i = |rho_i| mod 5, sum s = 4 - r, sum i s_i = 0. Una mossa (P1={a,b}, P2={c,d}) si applica se s_a+s_b e s_c+s_d
stanno in {2,3,4}; l'orbita e' la retta (s_a+k, s_b-k, s_c+k d', s_d-k d') con (a-b) + (c-d) d' = 0.
Cerco orbite disgiunte che coprano tutti i nodi senza residuo 4 (ILP): i nodi con un 4 e non coperti vanno a GKS."""
import itertools, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
nodes = [(r,) + s for r in range(4) for s in itertools.product(range(5), repeat=5)
         if (r + sum(s)) % 5 == 4 and sum(i * s[i] for i in range(5)) % 5 == 0]
idx = {v: i for i, v in enumerate(nodes)}
no4 = [v for v in nodes if 4 not in v[1:]]
print("nodi", len(nodes), "senza 4:", len(no4))
orbits = set()
for e in range(5):
    rest = [i for i in range(5) if i != e]
    for P1 in itertools.combinations(rest, 2):
        if P1[0] != rest[0]: continue
        P2 = tuple(i for i in rest if i not in P1)
        a, b = P1; c, d = P2
        dp = (-(a - b) * pow(c - d, -1, 5)) % 5
        for v in nodes:
            s = list(v[1:])
            if (s[a] + s[b]) % 5 not in (2, 3, 4) or (s[c] + s[d]) % 5 not in (2, 3, 4): continue
            orb = []
            for k in range(5):
                t = s[:]; t[a] = (t[a] + k) % 5; t[b] = (t[b] - k) % 5; t[c] = (t[c] + k * dp) % 5; t[d] = (t[d] - k * dp) % 5
                orb.append(idx[(v[0],) + tuple(t)])
            orbits.add((frozenset(orb), (P1, P2)))
orbits = sorted(orbits, key=lambda o: sorted(o[0]))
print("orbite distinte:", len(orbits))
A = np.zeros((len(nodes), len(orbits)))
for j, (o, _) in enumerate(orbits):
    for i in o: A[i, j] = 1
must = np.array([1 if 4 not in v[1:] else 0 for v in nodes])
# max copertura dei nodi senza 4 con orbite disgiunte
y = len(orbits)
c = -(must @ A)
res = milp(c, constraints=[LinearConstraint(A, 0, 1)], integrality=np.ones(y), bounds=Bounds(0, 1))
x = np.rint(res.x).astype(int)
cov = A @ x
left = [nodes[i] for i in range(len(nodes)) if must[i] and cov[i] == 0]
print("stato", res.status, "nodi senza 4 coperti:", int(must @ cov), "di", len(no4), "; scoperti:", len(left))
print("scoperti:", left[:40])
import json
json.dump({"left": left, "chosen": [[sorted(orbits[j][0]), orbits[j][1]] for j in range(y) if x[j]]}, open("k53/cover.json", "w"))
