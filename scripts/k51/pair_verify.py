"""k51: verifica diretta su coppie VERE di 5-nuclei (ctk) dell'isometria di pair_isom.py (res = 2, 3, 4):
x = (c_1..c_4, c'_1..c'_4) cariche; z = B^{-1}(x - x0); g(z) = M z + b. Per ogni taglia totale S <= Smax con S = res mod 5:
(1) g manda coppie di nuclei di totale S in coppie di totale S (biiezione: g ha inversa intera), (2) g^5 = id,
(3) f(z) mod 5 ha 5 classi uguali fra le coppie di totale S, (4) f(g z) = f(z) + cost."""
import sys, itertools
import numpy as np
from fractions import Fraction as Fr
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk
res = int(sys.argv[1]); Smax = int(sys.argv[2])
v = np.load(f"k51/pair_isom_good_{res}.npy")[0]
M = v[:64].reshape(8, 8); b = v[64:72]; f = v[72:80]
def Qc(c): return Fr(5, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))
def Qx(x):
    return sum(Qc([-sum(blk)] + list(blk)) for blk in (x[:4], x[4:]))
lin = []
for i in range(8):
    e = [0] * 8; e[i] = 1; lin.append(int(Qx(e) - Qx([-u for u in e])) // 2 % 5)
piv = next(i for i in range(8) if lin[i]); inv = pow(lin[piv], -1, 5)
B = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    if i == piv: B[piv, i] = 5
    else: B[i, i] = 1; B[piv, i] = (-lin[i] * inv) % 5
x0 = next(np.array(u) for u in itertools.product(range(5), repeat=8) if Qx(u).denominator == 1 and int(Qx(u)) % 5 == res)
Binv = np.linalg.inv(B)
cores = [(s, list(c)) for s, c in ctk.cores_upto(5, Smax)]
by = {}
for s, c in cores: by.setdefault(s, []).append(c[1:])
bad = 0; worst = []
for S in range(res, Smax + 1, 5):
    cnt = [0] * 5; img = set(); dom = set()
    for s1 in range(S + 1):
        for c in by.get(s1, []):
            for d in by.get(S - s1, []):
                x = np.array(c + d); z = np.rint(Binv @ (x - x0)).astype(np.int64)
                assert (B @ z + x0 == x).all()
                fz = int(f @ z) % 5; cnt[fz] += 1
                z2 = M @ z + b; x2 = B @ z2 + x0
                if Qx(list(x2)) != S: bad += 1
                if (int(f @ z2) - fz) % 5 == 0: bad += 1
                zz = z.copy()
                for _ in range(5): zz = M @ zz + b
                if not (zz == z).all(): bad += 1
                dom.add(tuple(x)); img.add(tuple(x2))
    if dom != img: bad += 1
    if len(set(cnt)) != 1: bad += 1
    worst.append((S, cnt[0] * 5 if len(set(cnt)) == 1 else cnt))
print(f"res={res}: totali S <= {Smax}: {[w for w in worst]}; violazioni {bad}")
