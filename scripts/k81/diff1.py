# r = 3, P_H: G-orbite di (Z/20)^4 dove le somme di phi_L e phi_R differiscono, con le norme Q mod 40
import itertools, sys
src = open("sym.py").read().split("for r in range(4):")[0]
exec(src)
r, which = int(sys.argv[1]), sys.argv[2]
v0 = 4 * r % 5
if r <= 1:
    pa, na = (v0, (v0 + 2) % 5) if which == "H" else ((v0 + 1) % 5, (v0 + 2) % 5)
else:
    pa, na = ((v0 + 1) % 5, (v0 + 2) % 5) if which == "H" else (v0, (v0 + 1) % 5)
sgn = -1 if r == 2 else 1
seen = set(); out = []
for y in itertools.product(range(N), repeat=4):
    if y in seen:
        continue
    o = {act(g, y) for g in G}; seen |= o
    sl = sum(phiL(z, r, pa, na) for z in o); sr = sum(phiR(z, r, which) for z in o)
    if sl != sgn * sr:
        Qm = (y[0]**2 + y[1]**2 + y[2]**2 + 5 * y[3]**2) % 40
        out.append((Qm, y, len(o), sl, sgn * sr))
from collections import Counter
print("orbite diverse:", len(out), "per Q mod 40:", sorted(Counter(t[0] for t in out).items()))
for t in sorted(out)[:30]:
    print(t)
