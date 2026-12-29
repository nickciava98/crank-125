"""k53: isometrie affini di ordine 5 della taglia totale sulle TERNE di 5-nuclei, classe per classe.
Classe (u, v) = (sum_j l_j, sum_j w_j l_j) mod 5, w = (0, 1, 2). Per ogni M in Aut(L3) (qfauto, chiusura completa)
la mappa z -> M z + (I - M) q, q = B^-1 (p0 - x_c), e' intera sulla classe se (I - M) q e' intero. Cerco M di ordine 5
con un funzionale f (mod 5) su L3 tale che f M = f e f.b != 0: f e' equidistribuita sulla classe a ogni taglia."""
import itertools, subprocess, sys, json
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import GF
W = [int(a) for a in (sys.argv[1] if len(sys.argv) > 1 else "0,1,2").split(",")]
nb = 3; D = 12
def Qc(c): return Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
def Qx(x): return sum(Qc([-sum(x[4*j:4*j+4])] + list(x[4*j:4*j+4])) for j in range(nb))
B = np.load("k53/triple_B.npy")
gram = open("k53/triple_gram.txt").read().strip()
out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                     capture_output=True, text=True).stdout.split("\n")
order = int(out[0]); ng = int(out[1])
gens = [np.array(eval(out[2 + i].replace("~", "")), dtype=np.int64).T for i in range(ng)]
I = np.eye(D, dtype=np.int64); seen = {I.tobytes(): I}; fr = [I]
while fr:
    nf = []
    for M in fr:
        for g in gens:
            N_ = g @ M; k = N_.tobytes()
            if k not in seen: seen[k] = N_; nf.append(N_)
    fr = nf
assert len(seen) == order
def ordr(M):
    k = 1; P = M.copy()
    while not (P == I).all(): P = M @ P; k += 1
    return k
els5 = [M for M in seen.values() if ordr(M) == 5]
print(f"|Aut(L3)| = {order}; elementi di ordine 5: {len(els5)}", flush=True)
# centro p0 (in x), funzionali
E = np.eye(D, dtype=np.int64)
Gm = sp.Matrix([[sp.Rational(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)])
h = sp.Matrix([sp.Rational(Qx(E[i]) - Qx(-E[i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
lj = np.zeros((nb, D), dtype=np.int64)
for j in range(nb):
    for i in range(4): lj[j, 4*j + i] = i + 1
Bs = sp.Matrix(B.tolist()); Binv = Bs.inv()
# nuclei sinistri di M - I mod 5 (cache)
def fixed_functionals(M):
    A = sp.Matrix(((M - I) % 5).T.tolist())
    ns = DomainMatrix.from_Matrix(A).convert_to(GF(5)).nullspace().to_Matrix()
    return [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)]
ff = [fixed_functionals(M) for M in els5]
res = {}
for u, v in itertools.product(range(5), repeat=2):
    xc = next(np.array(t) for t in itertools.product(range(5), repeat=4) for _ in [0]
              if False) if False else None
    # rappresentante: cerco x con l_0 = a, l_1 = b, l_2 = 0 tali che a + b = u, b = v (w = 0,1,2 e l_2 = 0)
    found = None
    for l in itertools.product(range(5), repeat=3):
        if (sum(l)) % 5 == u and sum(W[j] * l[j] for j in range(3)) % 5 == v: found = l; break
    xc = np.zeros(D, dtype=np.int64)
    for j in range(3): xc[4*j] = found[j]  # c_1 = l_j  => l_j = 1*c_1
    q = Binv * (p0 - sp.Matrix(xc.tolist()))
    good = []; ntrans = 0
    for M, fs in zip(els5, ff):
        b = (sp.Matrix(I.tolist()) - sp.Matrix(M.tolist())) * q
        if any(not x.is_integer for x in b): continue
        ntrans += 1
        bi = [int(x) for x in b]
        f = next((f for f in fs if sum(f[k] * bi[k] for k in range(D)) % 5), None)
        if f is not None:
            # muove i residui? residui l_j(x) con x = xc + B z
            Mx = (Bs * sp.Matrix(M.tolist()) * Binv)
            moves = any(int(x) % 5 for x in (sp.Matrix(lj.tolist()) * (Mx - sp.eye(D))).applyfunc(lambda t: t % 5))
            good.append({"M": M.tolist(), "b": bi, "f": f, "muove_residui": bool(moves)})
    res[f"{u},{v}"] = good
    print(f"classe (u,v)=({u},{v}) residui rapp. {found}: ordine 5 con traslazione intera {ntrans}, con f: {len(good)}"
          + (f", muovono i residui: {sum(g['muove_residui'] for g in good)}" if good else ""), flush=True)
json.dump(res, open("k53/triple_isom_good.json", "w"))
