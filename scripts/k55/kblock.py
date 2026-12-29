"""k55: un solo 5-nucleo. Per ogni sottospazio W di (Z^4/5)^* che contiene l (la taglia mod 5), il sottoreticolo
L_W = {x : phi(x) = 0 mod 5 per phi in W} e i suoi laterali dentro le classi di residuo s = 0..3: esiste una biiezione
affine di ordine 5, a traslazione intera, che conserva la taglia su un laterale? (Aut(L_W) con qfauto, orbita del
centro, stabilizzatore; Cauchy.) Coordinate: x = (c_1..c_4), c_0 = -sum x; l(x) = sum (i+1) x_i.
Uscita: per ogni W e ogni laterale con residuo <= 3, l'ordine dello stabilizzatore; in fondo i laterali con 5 | stab."""
import itertools, subprocess, sys
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import GF
from sympy.matrices.normalforms import hermite_normal_form

D = 4
def Qc(c): return Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
def Qx(x): return Qc([-sum(x)] + list(x))
E = np.eye(D, dtype=np.int64); I = E.copy()
ell = [1, 2, 3, 4]


def rref(rows):
    m = [list(r) for r in rows]; out = []
    for col in range(D):
        piv = next((r for r in m if r[col] % 5), None)
        if piv is None: continue
        inv = pow(piv[col], 3, 5); piv = [v * inv % 5 for v in piv]
        m = [r for r in m if r is not piv]
        m = [[(a - r[col] * b) % 5 for a, b in zip(r, piv)] for r in m]
        out = [[(a - r[col] * b) % 5 for a, b in zip(r, piv)] for r in out]
        out.append(piv); m = [r for r in m if any(r)]
    return tuple(sorted(tuple(r) for r in out))


vecs = [v for v in itertools.product(range(5), repeat=D) if any(v)]
Ws = {rref([ell])}; layer = set(Ws)
while layer:
    layer = {rref(list(w) + [list(v)]) for w in layer for v in vecs} - Ws
    Ws |= layer
Ws = sorted(Ws, key=lambda w: (len(w), w))
print(f"sottospazi W con l: {len(Ws)}", flush=True)
Gm = sp.Matrix([[sp.Rational(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)])
h = sp.Matrix([sp.Rational(Qx(E[i]) - Qx(-E[i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
found = []
for W in Ws:
    ns = DomainMatrix.from_Matrix(sp.Matrix([list(r) for r in W])).convert_to(GF(5)).nullspace().to_Matrix()
    gensL = [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)] + [list(5 * E[i]) for i in range(D)]
    Bs = hermite_normal_form(sp.Matrix(gensL).T); Binv = Bs.inv()
    Gp = Bs.T * Gm * Bs
    gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]"
    out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                         capture_output=True, text=True).stdout.split("\n")
    order = int(out[0]); ng = int(out[1])
    gens = [np.array(eval(out[2 + i].replace("~", "")), dtype=np.int64).T for i in range(ng)]
    seen = set(); res = []
    for x in itertools.product(range(5), repeat=D):
        cls = tuple(sum(a * b for a, b in zip(r, x)) % 5 for r in W)
        if cls in seen: continue
        seen.add(cls)
        s = sum(a * b for a, b in zip(ell, x)) % 5
        if (s == 4) != (len(sys.argv) > 1 and sys.argv[1] == "ctrl"): continue
        q = Binv * (p0 - sp.Matrix(list(x)))
        den = int(sp.ilcm(*[sp.fraction(v)[1] for v in q]))
        qn = np.array([int(v * den) % den for v in q], dtype=np.int64)
        orb = {qn.tobytes()}; fr = [qn]
        while fr:
            nf = []
            for v in fr:
                for g in gens:
                    w = (g @ v) % den
                    if w.tobytes() not in orb: orb.add(w.tobytes()); nf.append(w)
            fr = nf
        st = order // len(orb)
        res.append((cls, s, st))
        if st % 5 == 0: found.append((W, cls, s, st))
    print(f"W = {W}: |Aut| = {order}, laterali con residuo <= 3: {len(res)}, stabilizzatori {sorted({r[2] for r in res})}", flush=True)
print(f"\nlaterali con residuo <= 3 e stabilizzatore divisibile per 5: {len(found)}")
for f in found[:40]: print(f)
