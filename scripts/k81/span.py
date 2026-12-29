# riga 7, giro 72: le identità Π nello span delle relazioni fra serie theta di classi mod 20 della forma
# Q = y1^2+y2^2+y3^2+5y4^2. R1: theta(a + 20Z^4) = theta(g a + 20Z^4), g in G (96 automorfismi interi).
# R2: theta(b + M0) = theta(s b + M0), s in S5 trasportato dalla Proposizione Delta, M0 = Delta(A4) ⊃ 20Z^4,
# quando s b è intero. Test: delta = phi_L -+ phi_R (vettore sulle G-orbite) sta nello span di R2 modulo p?
import itertools, sys
import numpy as np
from fractions import Fraction as F
sys.path.insert(0, ".")
from sym import phiL, phiR
N = 20
P = 2147483629
pts = list(itertools.product(range(N), repeat=4))
idx = {y: i for i, y in enumerate(pts)}
# G-orbite
G = []
for perm in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=4):
        G.append((perm, s))
def act(g, y):
    perm, s = g
    return tuple(s[i] * y[perm[i]] % N for i in range(3)) + (s[3] * y[3] % N,)
orb = {}
reps = []
for y in pts:
    if y in orb:
        continue
    o = len(reps); reps.append(y)
    for g in G:
        orb[act(g, y)] = o
NO = len(reps)
print("G-orbite su (Z/20)^4:", NO)
# M0: classi di Z^4 / M0 con la mappa inversa di Delta
Mi = [[F(1, 20), F(1, 10), F(1, 10), F(1, 4)], None, None, None]
def Dlin(z):
    z0, z1, z2, z3, z4 = z
    return (5 * (z1 + z2 + z3 + z4), 3 * z1 + z2 - z3 - 3 * z4, z1 - 3 * z2 + 3 * z3 - z4, z1 + z4 - z2 - z3)
import sympy
Mm = sympy.Matrix([[5, 5, 5, 5], [3, 1, -1, -3], [1, -3, 3, -1], [1, -1, -1, 1]])
Minv = Mm.inv()
def zof(y):
    z14 = [sum(F(int(Minv[i, k].p), int(Minv[i, k].q)) * y[k] for k in range(4)) for i in range(4)]
    return [-sum(z14)] + z14
def in_M0(y):  # y in M0 iff z intero
    return all(x.denominator == 1 for x in zof(y))
# classi di Z^4/M0: rappresentanti mod 20, raggruppati
cls = {}
creps = []
keyc = {}
for y in pts:
    k = tuple(x - (x.numerator // x.denominator) for x in zof(y))
    if k not in keyc:
        keyc[k] = len(creps); creps.append(y)
    cls[y] = keyc[k]
print("classi Z^4/M0:", len(creps))
members = [[] for _ in creps]
for y, c in cls.items():
    members[c].append(y)
def vec_of_class(c):
    v = np.zeros(NO, dtype=np.int64)
    for y in members[c]:
        v[orb[y]] += 1
    return v
S5 = list(itertools.permutations(range(5)))
par = list(range(len(creps)))
def find(a):
    while par[a] != a:
        par[a] = par[par[a]]; a = par[a]
    return a
for c, b in enumerate(creps):
    z = zof(b)
    for s in S5:
        zs = [z[s[i]] for i in range(5)]
        y2 = Dlin(zs)
        if all(F(x).denominator == 1 for x in y2):
            c2 = cls[tuple(int(x) % N for x in y2)]
            par[find(c)] = find(c2)
rows = [vec_of_class(c) - vec_of_class(find(c)) for c in range(len(creps)) if find(c) != c]
print("componenti S5 sulle classi:", len({find(c) for c in range(len(creps))}))
print("relazioni R2:", len(rows))
def rank_mod(Mx):
    A = (np.array(Mx, dtype=np.int64) % P)
    r = 0; m, n = A.shape
    for col in range(n):
        piv = None
        for i in range(r, m):
            if A[i, col]:
                piv = i; break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, col]), P - 2, P)
        A[r] = (A[r] * inv) % P
        nz = np.nonzero(A[:, col])[0]
        for i in nz:
            if i != r:
                A[i] = (A[i] - A[i, col] * A[r]) % P
        r += 1
        if r == m:
            break
    return r
R = np.array(rows, dtype=np.int64)
# riduci: solo colonne usate
base_rank = rank_mod(R)
print("rango di R2:", base_rank)
def target(r, which):
    v0 = 4 * r % 5
    if r <= 1:
        pa, na = (v0, (v0 + 2) % 5) if which == "H" else ((v0 + 1) % 5, (v0 + 2) % 5)
    else:
        pa, na = ((v0 + 1) % 5, (v0 + 2) % 5) if which == "H" else (v0, (v0 + 1) % 5)
    sgn = -1 if r == 2 else 1
    v = np.zeros(NO, dtype=np.int64)
    for y in pts:
        d = phiL(y, r, pa, na) - sgn * phiR(y, r, which)
        if d:
            v[orb[y]] += d
    return v
for r in range(4):
    for w in "HG":
        t = target(r, w)
        if not t.any():
            print("r", r, w, ": differenza nulla sulle G-orbite (criterio di simmetria)")
            continue
        rk = rank_mod(np.vstack([R, t]))
        print("r", r, w, ": nello span di R2 (mod p):", rk == base_rank)
