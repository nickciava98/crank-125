"""k47: r_k(kappa), taglia e h = c3(kappa) come funzioni delle coordinate alpha di GKS (alpha_4 = 1 - sum).
(1) fit esatto (razionale) di r_k e |kappa| come polinomi di grado <= 2 in alpha_0..alpha_3 sui nuclei <= 300,
    verificato su tutti i nuclei <= Nmax; (2) h mod 5 dipende solo da alpha mod 5? (tabella)."""
import itertools
import sys
from collections import defaultdict
from fractions import Fraction
import sympy as sp
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente")
import ctk, common

Nmax = int(sys.argv[1])
a = sp.symbols("a0:4")
mons = [sp.Integer(1)] + list(a) + [a[i] * a[j] for i in range(4) for j in range(i, 4)]
data = []
for size, c in ctk.cores_upto(5, Nmax):
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    cc, _ = common.core_quotient(list(kap))
    S = sum(sum(cc[:k + 1]) for k in range(4))
    if (S - 1) % 5:  # alpha intero solo per taglia = 4 mod 5 (cfr. common.alpha)
        continue
    al = common.alpha(cc)
    data.append((al, size, ctk.rvec(kap, 5), ctk.garvan_c3(list(kap), 5)))
print("nuclei con alpha intero, taglia <=", Nmax, ":", len(data))
def fit(vals, sub):
    A = sp.Matrix([[m.subs(dict(zip(a, al[:4]))) for m in mons] for al in sub])
    b = sp.Matrix(vals)
    sol = (A.T * A).LUsolve(A.T * b)
    return sp.expand(sum(sol[i] * mons[i] for i in range(len(mons))))
sub = [d for d in data if d[1] <= 300][:200]
polys = {"taglia": fit([d[1] for d in sub], [d[0] for d in sub])}
for k in range(5):
    polys[f"r{k}"] = fit([d[2][k] for d in sub], [d[0] for d in sub])
for name, P in polys.items():
    f = sp.lambdify(a, P)
    ok = all(f(*al[:4]) == (size if name == "taglia" else r[int(name[1])]) for al, size, r, h in data)
    print(f"{name} = {P}   esatto su tutti: {ok}")
tab = defaultdict(set)
for al, size, r, h in data:
    tab[tuple(x % 5 for x in al[:4])].add(h)
print("h mod 5 funzione di alpha mod 5:", all(len(v) == 1 for v in tab.values()), "; classi viste:", len(tab))
tab25 = defaultdict(set)
for al, size, r, h in data:
    tab25[tuple(x % 25 for x in al[:4])].add(h)
print("h mod 5 funzione di alpha mod 25:", all(len(v) == 1 for v in tab25.values()))
