"""k51: isometrie affini della taglia totale sulle COPPIE di 5-nuclei (k, k') con |k| + |k'| = res (mod 5).
Cariche c, c' in Z^5 (somma 0), coordinate x = (c_1..c_4, c'_1..c'_4) in Z^8; taglia totale T(x) = Q(c) + Q(c')
con Q(c) = (5/2)|c|^2 + sum i c_i. Classe: T = res mod 5 (affine: T mod 5 = sum i c_i + sum i c'_i). Reticolo L' di
indice 5, Aut(L', parte quadratica) con qfauto, chiusura del gruppo, elementi con traslazione intera che fissano il
centro; per ognuno: ordine, e se esiste un funzionale f (mod 5) su L' con f(Mz + b) - f(z) = costante != 0
(cioe' f M = f mod 5 e f b != 0): allora f e' una statistica equidistribuita mod 5 sulla classe, per ogni taglia."""
import itertools, subprocess, sys
import numpy as np
from fractions import Fraction as Fr
res = int(sys.argv[1]) if len(sys.argv) > 1 else 3
t = 5
# taglia nelle coordinate c_1..c_4 (c_0 = -somma): Q = (5/2)(c0^2 + sum c_i^2) + sum i c_i
def Qfull(x):  # x: 8 interi
    tot = Fr(0)
    for blk in (x[:4], x[4:]):
        c = [-sum(blk)] + list(blk)
        tot += Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
    return tot
# matrice di Gram G (Hessiana) e gradiente h in 0
E = np.eye(8, dtype=np.int64)
G = np.zeros((8, 8), dtype=object); h = np.zeros(8, dtype=object)
for i in range(8):
    h[i] = Qfull(E[i]) - Qfull(-E[i])  # 2 * lineare
    h[i] = h[i] / 2
    for j in range(8):
        G[i, j] = Qfull(E[i] + E[j]) - Qfull(E[i]) - Qfull(E[j]) + Qfull(0 * E[0])
lin = [int(h[i]) % 5 for i in range(8)]
# base di L' = {z: lin . z = 0 mod 5}
piv = next(i for i in range(8) if lin[i]); inv = pow(lin[piv], -1, 5)
B = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    if i == piv: B[piv, i] = 5
    else: B[i, i] = 1; B[piv, i] = (-lin[i] * inv) % 5
Gp = np.array([[sum(B[a, i] * G[a, b] * B[b, j] for a in range(8) for b in range(8)) for j in range(8)] for i in range(8)], dtype=object)
gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(8)) for i in range(8)) + "]"
out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                     capture_output=True, text=True).stdout.split("\n")
order = int(out[0]); ng = int(out[1])
gens = [np.array(eval(out[2 + i].replace("~", "")), dtype=np.int64).T for i in range(ng)]
print(f"res={res}: |Aut(L')| = {order}, generatori {ng}", flush=True)
# punto base nella classe e centro p (razionale) in coordinate z: x = x0 + B z
x0 = next(np.array(v) for v in itertools.product(range(5), repeat=8) if int(Qfull(v)) % 5 == res and Qfull(v).denominator == 1)
import sympy as sp
Gs = sp.Matrix(Gp.tolist()); Bs = sp.Matrix(B.tolist())
grad0 = sp.Matrix([sp.Rational(Qfull(x0 + E[i]) - Qfull(x0 - E[i])) / 2 for i in range(8)])
p = -Gs.inv() * (Bs.T * grad0)
den = int(sp.ilcm(*[sp.fraction(v)[1] for v in p]))
pn = np.array([int(v * den) for v in p], dtype=object)
# chiusura
I = np.eye(8, dtype=np.int64); seen = {I.tobytes(): I}; fr = [I]
while fr:
    nf = []
    for M in fr:
        for g in gens:
            N_ = g @ M; k = N_.tobytes()
            if k not in seen: seen[k] = N_; nf.append(N_)
    fr = nf
assert len(seen) == order
stats = {}; good = []
for M in seen.values():
    bn = pn - M.astype(object).dot(pn)  # den * b
    if any(int(v) % den for v in bn): continue
    b = np.array([int(v) // den for v in bn], dtype=np.int64)
    k = 1; P = M.copy()
    while not (P == I).all(): P = M @ P; k += 1
    # funzionali f con f M = f (mod 5): nucleo sinistro di (M - I) mod 5
    A = sp.Matrix(((M - I) % 5).T.tolist())
    # risolvo A f = 0 su F5 per enumerazione se piccolo: uso nullspace mod 5 via sympy GF
    from sympy.polys.matrices import DomainMatrix
    from sympy import GF
    dm = DomainMatrix.from_Matrix(A).convert_to(GF(5))
    ns = dm.nullspace().to_Matrix()
    fs = [list(ns.row(i)) for i in range(ns.rows)] if ns.rows else []
    shift = any(int(sum(int(f[j]) * int(b[j]) for j in range(8))) % 5 for f in fs)
    stats[(k, shift)] = stats.get((k, shift), 0) + 1
    if k == 5 and shift: good.append((M, b, fs))
print("isometrie affini integre che conservano la taglia: (ordine, esiste f con spostamento costante != 0) -> numero")
for kk in sorted(stats): print("  ", kk, stats[kk])
print(f"elementi di ordine 5 con una statistica lineare equidistribuita: {len(good)}")
# conservano il residuo del primo nucleo? l1(x) = sum_{i=1}^4 i c_i (mod 5) sul primo blocco, in z: l1(x0 + B z)
l1 = np.array([1, 2, 3, 4, 0, 0, 0, 0]); l1z = (l1 @ B) % 5
keep = [1 for M, b, fs in good if ((l1z @ M - l1z) % 5 == 0).all() and int(l1z @ b) % 5 == 0]
print(f"  di questi, conservano |k| mod 5 del primo nucleo: {len(keep)}")
if good:
    M, b, fs = good[0]
    f = next(f for f in fs if int(sum(int(f[j]) * int(b[j]) for j in range(8))) % 5)
    print("  esempio M =", M.tolist(), " b =", b.tolist(), " f (in z) =", [int(v) for v in f])
    np.save(f"k51/pair_isom_good_{res}.npy", np.array([np.concatenate([M.reshape(-1), b, np.array([int(v) for v in f])]) for M, b, fs in good[:1]]))
