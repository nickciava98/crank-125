"""k53: reticolo delle TERNE di 5-nuclei (rho_a, rho_b, rho_c) in posizioni con pesi w = (0, 1, 2) di mu.
Cariche c in Z^5 (somma 0) per blocco, coordinate x = (c_1..c_4) x 3 in Z^12. Taglia Q = sum_blocchi (5/2)|c|^2 + sum i c_i.
l(blocco) = sum i c_i mod 5 = taglia mod 5. L3 = {x : sum_j l_j = 0, sum_j w_j l_j = 0 (mod 5)}, indice 25.
Stampa la Gram di L3 (parte quadratica) e la base B (colonne) per GP."""
import numpy as np, sys
from fractions import Fraction as Fr
W = [0, 1, 2]
nb = 3; D = 4 * nb
def Qc(c): return Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
def Qx(x): return sum(Qc([-sum(x[4*j:4*j+4])] + list(x[4*j:4*j+4])) for j in range(nb))
E = np.eye(D, dtype=np.int64)
G = [[Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j]) for j in range(D)] for i in range(D)]
lin = [[(k + 1) if 4*j <= i < 4*j + 4 and k == i - 4*j else 0 for i in range(D)] for j in range(nb) for k in [None]]
# funzionali l_j(x) = sum_{i=1..4} i c_i del blocco j
lj = np.zeros((nb, D), dtype=np.int64)
for j in range(nb):
    for i in range(4): lj[j, 4*j + i] = i + 1
F = np.array([lj.sum(0) % 5, (sum(W[j] * lj[j] for j in range(nb))) % 5])
# base di L3 = nucleo di F mod 5 dentro Z^D: Hermite via sympy
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
# generatori: 5 e_i e una base del nucleo mod 5
from sympy.polys.matrices import DomainMatrix
from sympy import GF
ns = DomainMatrix.from_Matrix(sp.Matrix(F.tolist())).convert_to(GF(5)).nullspace().to_Matrix()
gens = [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)] + [list(5 * E[i]) for i in range(D)]
H = hermite_normal_form(sp.Matrix(gens).T)  # colonne = base
B = np.array(H.tolist(), dtype=object)
assert B.shape == (D, D), B.shape
det = abs(sp.Matrix(B.tolist()).det()); assert det == 25, det
Gm = sp.Matrix([[int(G[i][j]) for j in range(D)] for i in range(D)])
Gp = (sp.Matrix(B.tolist()).T * Gm * sp.Matrix(B.tolist()))
np.save("k53/triple_B.npy", np.array(B.tolist(), dtype=np.int64))
print("[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]")
