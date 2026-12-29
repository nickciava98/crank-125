"""RC-001: l'isometria g della Proposizione B in coordinate di cariche x = (c1..c4, d1..d4) (c0, d0 = −somma), dalla
matrice salvata da k51/pair_isom.py (coordinate di reticolo z, x = x0 + Bz). Stampa g(x) = (A x + b0)/5 e verifica
in aritmetica esatta: (i) T(gx) = T(x) come polinomio, (ii) g(x) intero per ogni x della classe T ≡ M (mod 5),
(iii) g^5 = id, (iv) f(gx) − f(x) ≡ costante ≠ 0 per la f della Remark. Poi ricava una g con f∘g = f + 1 (potenza)."""
import itertools, numpy as np, sympy as sp
from fractions import Fraction as Fr
L = (str(__import__('pathlib').Path(__file__).resolve().parents[3]) + '/scripts/k51')
def T(x):
    tot = 0
    for blk in (x[:4], x[4:]):
        c = [-sum(blk)] + list(blk)
        tot += sp.Rational(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
    return sp.expand(tot)
lin = [int((T([1 if j == i else 0 for j in range(8)]) - T([-1 if j == i else 0 for j in range(8)])) / 2) % 5 for i in range(8)]
piv = next(i for i in range(8) if lin[i]); inv = pow(lin[piv], -1, 5)
B = sp.zeros(8, 8)
for i in range(8):
    if i == piv: B[piv, i] = 5
    else: B[i, i] = 1; B[piv, i] = (-lin[i] * inv) % 5
F = {2: lambda c, d: -2*c[2]-2*c[3]-c[4]+2*d[1]-2*d[4]+1, 3: lambda c, d: -2*c[2]+2*c[4]+d[1]+2*d[2]+2*d[3],
     4: lambda c, d: c[2]+c[3]-2*c[4]-2*d[1]+d[2]+d[3]}
X = sp.symbols('x1:9'); xv = sp.Matrix(X)
for res in (2, 3, 4):
    a = np.load(f'{L}/pair_isom_good_{res}.npy')[0]
    M = sp.Matrix(8, 8, [int(v) for v in a[:64]]); bz = sp.Matrix([int(v) for v in a[64:72]])
    x0 = next(sp.Matrix(v) for v in itertools.product(range(5), repeat=8) if T(list(v)) % 5 == res and T(list(v)).q == 1)
    Ax = B * M * B.inv(); bx = x0 + B * bz - Ax * x0
    g = Ax * xv + bx
    ok_size = sp.expand(T(list(g)) - T(list(xv))) == 0
    ok_int = all(all(t.q == 1 for t in (Ax * sp.Matrix(v) + bx)) for v in itertools.product(range(5), repeat=8) if T(list(v)) % 5 == res)
    g5 = xv
    for _ in range(5): g5 = (Ax * g5 + bx).applyfunc(sp.expand)
    ok_ord = g5 == xv
    def fx(v):
        c = [-sum(v[:4])] + list(v[:4]); d = [-sum(v[4:])] + list(v[4:]); return F[res](c, d)
    df = sp.expand(fx(list(g)) - fx(list(xv)))
    vals = {int(df.subs(dict(zip(X, v)))) % 5 for v in itertools.product(range(5), repeat=8) if T(list(v)) % 5 == res}
    k = vals.pop() if len(vals) == 1 else None
    print(f"M ≡ {res}: 5·A =", (5 * Ax).tolist(), " 5·b =", list(5 * bx))
    print(f"   T∘g = T: {ok_size}; intera sulla classe: {ok_int}; g^5 = id: {ok_ord}; f∘g − f = {df} (mod 5: {k})")
    if k:
        e = pow(k, -1, 5); ge = xv
        for _ in range(e): ge = (Ax * ge + bx).applyfunc(sp.expand)
        d1 = sp.expand(fx(list(ge)) - fx(list(xv)))
        v1 = {int(d1.subs(dict(zip(X, v)))) % 5 for v in itertools.product(range(5), repeat=8) if T(list(v)) % 5 == res}
        print(f"   g^{e}: f∘g^{e} − f sulla classe ≡ {v1}; 5·g^{e}(x) =", [sp.expand(5 * t) for t in ge])
