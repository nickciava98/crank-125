"""k53: isometrie affini di ordine 5 della taglia totale su k-uple di 5-nuclei, classe per classe (generale).
Uso: kiso.py nb pesi|- [tag]. Vincoli: sum_j l_j (sempre) e, se pesi dati, sum_j w_j l_j (mod 5), l_j = taglia mod 5.
Con pesi '-' solo il primo vincolo (controllo positivo: coppie del Teorema B, classi 2, 3, 4 con mosse).
Per ogni classe: elementi M di ordine 5 di Aut(L) (qfauto, chiusura completa) con traslazione intera e un f (mod 5),
f M = f, f.b != 0. Stampa anche se M muove i residui dei singoli nuclei."""
import itertools, subprocess, sys, json
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import GF
from sympy.matrices.normalforms import hermite_normal_form
nb = int(sys.argv[1]); W = None if sys.argv[2] == "-" else [int(a) for a in sys.argv[2].split(",")]
tag = sys.argv[3] if len(sys.argv) > 3 else f"{nb}_{sys.argv[2]}"
D = 4 * nb
def Qc(c): return Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
def Qx(x): return sum(Qc([-sum(x[4*j:4*j+4])] + list(x[4*j:4*j+4])) for j in range(nb))
E = np.eye(D, dtype=np.int64)
lj = np.zeros((nb, D), dtype=np.int64)
for j in range(nb):
    for i in range(4): lj[j, 4*j + i] = i + 1
rows = [lj.sum(0) % 5] + ([sum(W[j] * lj[j] for j in range(nb)) % 5] if W else [])
F = np.array(rows)
ns = DomainMatrix.from_Matrix(sp.Matrix(F.tolist())).convert_to(GF(5)).nullspace().to_Matrix()
gensL = [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)] + [list(5 * E[i]) for i in range(D)]
Bs = hermite_normal_form(sp.Matrix(gensL).T); assert Bs.shape == (D, D)
idx = abs(Bs.det()); Binv = Bs.inv()
Gm = sp.Matrix([[sp.Rational(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)])
Gp = Bs.T * Gm * Bs
gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]"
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
print(f"nb={nb} pesi={W} indice {idx}: |Aut(L)| = {order}; elementi di ordine 5: {len(els5)}", flush=True)
h = sp.Matrix([sp.Rational(Qx(E[i]) - Qx(-E[i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
def fixed_functionals(M):
    A = sp.Matrix(((M - I) % 5).T.tolist())
    n_ = DomainMatrix.from_Matrix(A).convert_to(GF(5)).nullspace().to_Matrix()
    return [[int(v) % 5 for v in n_.row(i)] for i in range(n_.rows)]
ff = [fixed_functionals(M) for M in els5]
Ls = sp.Matrix(lj.tolist())
res = {}; seen_cls = set()
for l in itertools.product(range(5), repeat=nb):
    cls = tuple(int(r @ np.array([l[j] for j in range(nb)] if False else 0) ) for r in []) or \
          (sum(l) % 5,) + ((sum(W[j] * l[j] for j in range(nb)) % 5,) if W else ())
    if cls in seen_cls: continue
    seen_cls.add(cls)
    xc = np.zeros(D, dtype=np.int64)
    for j in range(nb): xc[4*j] = l[j]
    q = Binv * (p0 - sp.Matrix(xc.tolist()))
    good = []; ntrans = 0
    for M, fs in zip(els5, ff):
        b = (sp.eye(D) - sp.Matrix(M.tolist())) * q
        if any(not x.is_integer for x in b): continue
        ntrans += 1
        bi = [int(x) for x in b]
        f = next((f for f in fs if sum(f[k] * bi[k] for k in range(D)) % 5), None)
        if f is not None:
            Mx = Bs * sp.Matrix(M.tolist()) * Binv
            # residui dopo la mappa: l(x') con x' = p0 + Mx (x - p0); muove se l Mx != l (mod 5) o traslazione != 0
            tr = (sp.eye(D) - Mx) * p0
            moves = any(int(v) % 5 for v in (Ls * Mx - Ls)) or any((v % 5) != 0 for v in (Ls * tr))
            good.append({"M": M.tolist(), "b": bi, "f": f, "muove": bool(moves)})
    res[str(cls)] = {"rapp": list(l), "good": good}
    print(f"classe {cls} rapp. {l}: ordine 5 con traslazione intera {ntrans}, con f {len(good)}"
          + (f" (muovono i residui {sum(g['muove'] for g in good)})" if good else ""), flush=True)
json.dump({"B": [[int(v) for v in Bs.row(i)] for i in range(D)], "res": res}, open(f"k53/kiso_{tag}.json", "w"))
