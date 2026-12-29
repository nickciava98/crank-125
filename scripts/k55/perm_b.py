"""k55: Proposizione A0-perm, classe (b), controllo diretto (RN-003 di adversarial review, giro 55).
(1) G_s = mappe affini z -> M(z - p0) + p0, M in Aut(L0) (L0 = {l = 0 mod 5}, qfauto + chiusura del gruppo), che mandano
    i 5-nuclei di residuo s in 5-nuclei di residuo s: ordini attesi 12, 8, 8, 12 (s = 0..3) e 10 (s = 4, D5 di GKS).
(2) X'_S enumerato per intero (6-uple vere), classi = multinsiemi delle G-orbite dei sei componenti; per ogni classe il
    numero di elementi contato davvero, confrontato con prod |O_u|^{m_u} * 144 / prod m_u! e ridotto mod 5.
Uso: python k55/perm_b.py S"""
import sys, itertools, subprocess
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import factorial, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
sys.path.insert(0, "../toolkit")
import ctk

S = int(sys.argv[1]) if len(sys.argv) > 1 else 19
cores = [(s, tuple(c)) for s, c in ctk.cores_upto(5, max(S, 30))]
size = {c: s for s, c in cores}
# coordinate x = (c1..c4), c0 = -sum x; l(x) = sum (i+1) x_i
def tox(c): return sp.Matrix(c[1:])
def toc(x): return tuple([-sum(x)] + list(x))
D = 4
E = sp.eye(D)
def Qx(x): return F(5, 2) * sum(v * v for v in toc(list(x))) + sum(i * v for i, v in enumerate(toc(list(x))))
Gm = sp.Matrix([[sp.Rational(Qx(E[:, i] + E[:, j]) - Qx(E[:, i]) - Qx(E[:, j])) for j in range(D)] for i in range(D)])
h = sp.Matrix([sp.Rational(Qx(E[:, i]) - Qx(-E[:, i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
# L0 = {x : x1 + 2x2 + 3x3 + 4x4 = 0 mod 5}: base di Hermite
cand = [list(v) for v in itertools.product(range(-1, 6), repeat=4) if (v[0] + 2 * v[1] + 3 * v[2] + 4 * v[3]) % 5 == 0]
Bs = hermite_normal_form(sp.Matrix([[5, 0, 0, 0], [0, 5, 0, 0], [0, 0, 5, 0], [0, 0, 0, 5], [1, 2, 0, 0], [1, 0, 3, 0], [1, 0, 0, 1], [0, 1, 1, 0]]).T)
assert abs(Bs.det()) == 5
for c in cand[:50]: assert all(v.is_integer for v in Bs.inv() * sp.Matrix(c))
Gp = Bs.T * Gm * Bs
gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]"
out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                     capture_output=True, text=True).stdout.split("\n")
order = int(out[0]); ng = int(out[1])
gens = [sp.Matrix(eval(out[2 + i].replace("~", ""))).T for i in range(ng)]
grp = {tuple(sp.eye(D)): sp.eye(D)}; fr = [sp.eye(D)]
while fr:
    nf = []
    for M in fr:
        for g in gens:
            N_ = g * M
            if tuple(N_) not in grp: grp[tuple(N_)] = N_; nf.append(N_)
    fr = nf
assert len(grp) == order, (len(grp), order)
Ms = [Bs * M * Bs.inv() for M in grp.values()]          # in coordinate x
G = {}
for s in range(5):
    cs = [c for _, c in cores if size[c] % 5 == s]
    ok = []
    for M in Ms:
        good = True
        for c in cs:
            y = M * (tox(c) - p0) + p0
            if any(not v.is_integer for v in y): good = False; break
            d = toc([int(v) for v in y])
            if d not in size or size[d] != size[c]: good = False; break
        if good: ok.append(M)
    G[s] = ok
print(f"(1) |Aut(L0)| = {order}; |G_s| per s = 0..4: {[len(G[s]) for s in range(5)]}", flush=True)
orb = {}
for s in range(4):
    for _, c in cores:
        if size[c] % 5 != s or c in orb: continue
        O = {toc([int(v) for v in M * (tox(c) - p0) + p0]) for M in G[s]}
        for d in O: orb[d] = (min(O), len(O))
by = defaultdict(list)
for sz, c in cores:
    if sz % 5 != 4 and sz <= S: by[sz].append(c)
cls = Counter(); tot = 0
def rec(k, left, acc, mu):
    global tot
    if k == 6:
        if left == 0 and mu % 5 == 0:
            tot += 1; cls[tuple(sorted(orb[c][0] for c in acc))] += 1
        return
    for sz in range(left + 1):
        for c in by[sz]:
            acc.append(c); rec(k + 1, left - sz, acc, mu + (k - 1) * sz if k >= 1 else mu); acc.pop()
rec(0, S, [], 0)
bad = mism = 0
osz = {orb[c][0]: orb[c][1] for c in orb}
for key, n in cls.items():
    m = Counter(key)
    f = prod(osz[u] ** k for u, k in m.items()) * 144 // prod(factorial(k) for k in m.values())
    if f != n: mism += 1
    if n % 5 == 0: bad += 1
print(f"(2) S = {S}: |X'_S| = {tot}, classi {len(cls)}, formula diversa dal conteggio: {mism}, classi con numero multiplo di 5: {bad}")
print(f"    taglie delle G-orbite dei nuclei con residuo <= 3: {sorted(Counter(osz.values()).items())}")
