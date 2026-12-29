# riga 7, giro 72: gruppo generato da G (automorfismi interi di Q = y1^2+y2^2+y3^2+5y4^2) e da S5 trasportato con
# la mappa lineare della Proposizione Delta, z = c + rho/5 -> y = (U, A, B, v).
from fractions import Fraction as F
import itertools
def D(z):  # z in Q^5 con somma 0 -> y = (U, A, B, v)
    z0, z1, z2, z3, z4 = z
    return (5 * (z1 + z2 + z3 + z4), 3 * z1 + z2 - z3 - 3 * z4, z1 - 3 * z2 + 3 * z3 - z4, z1 + z4 - z2 - z3)
# inversa: risolvi per (z1..z4) dato y, z0 = -sum
import numpy as np
M = np.array([[5, 5, 5, 5], [3, 1, -1, -3], [1, -3, 3, -1], [1, -1, -1, 1]], dtype=object)
def inv4(Mo):
    Mf = [[F(int(x)) for x in row] for row in Mo]
    n = 4; A = [row[:] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(Mf)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]
Mi = inv4(M)
def mat_of(fn):
    cols = []
    for j in range(4):
        e = [F(0)] * 4; e[j] = F(1)
        cols.append(fn(e))
    return tuple(tuple(cols[j][i] for j in range(4)) for i in range(4))
def perm_y(sig):
    def fn(y):
        z14 = [sum(Mi[i][k] * y[k] for k in range(4)) for i in range(4)]
        z = [-sum(z14)] + z14
        zp = [z[sig[i]] for i in range(5)]
        return list(D(zp))
    return mat_of(fn)
def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)) for i in range(4))
Qd = [1, 1, 1, 5]
def isom(m):
    return all(sum(Qd[k] * m[k][i] * m[k][j] for k in range(4)) == (Qd[i] if i == j else 0) for i in range(4) for j in range(4))
gens = []
# G: permutazioni di y1..y3 (ordine (U, A, B) = y1, y2, y3; v = y4) e segni
for p in [(1, 0, 2), (0, 2, 1)]:
    gens.append(tuple(tuple(F(int(p[i] == j)) if i < 3 and j < 3 else F(int(i == j and i == 3)) for j in range(4)) for i in range(4)))
for s in range(4):
    gens.append(tuple(tuple(F(-1 if (i == j == s) else int(i == j)) for j in range(4)) for i in range(4)))
gs5 = [perm_y((1, 0, 2, 3, 4)), perm_y((1, 2, 3, 4, 0))]
print("S5 trasportato isometrico:", [isom(g) for g in gs5], "G isometrico:", all(isom(g) for g in gens))
I = tuple(tuple(F(int(i == j)) for j in range(4)) for i in range(4))
def closure(gs, cap=200000):
    seen = {I}; frontier = [I]
    while frontier:
        nf = []
        for a in frontier:
            for g in gs:
                b = mul(g, a)
                if b not in seen:
                    seen.add(b); nf.append(b)
                    if len(seen) > cap:
                        return None
        frontier = nf
    return seen
for name, gs in [("G", gens), ("S5'", gs5), ("<G,S5'>", gens + gs5)]:
    c = closure(gs)
    print(name, "ordine", None if c is None else len(c))
    if c is not None and name == "<G,S5'>":
        dens = sorted({x.denominator for m in c for row in m for x in row})
        print("  denominatori", dens)
