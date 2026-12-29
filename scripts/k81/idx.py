# indici dei reticoli: M0 = Delta(A4), MG = intersezione dei g(M0) per g in G, K = MG ∩ 20 Z^4
from sympy import Matrix
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ
import itertools
# base di A4: c = e_i - e_0 (i = 1..4) -> Delta lineare (U, A, B, v)
def D(c):
    c0, c1, c2, c3, c4 = c
    return [5 * (c1 + c2 + c3 + c4), 3 * c1 + c2 - c3 - 3 * c4, c1 - 3 * c2 + 3 * c3 - c4, c1 + c4 - c2 - c3]
B0 = Matrix([D([-1 if j == 0 else int(j == i) for j in range(5)]) for i in range(1, 5)]).T  # colonne = base di M0
print("det M0:", B0.det(), "SNF:", smith_normal_form(B0, domain=ZZ).diagonal())
# intersezione di reticoli via duali: (L1 ∩ L2)^* = L1^* + L2^*; con basi intere uso l'algoritmo HNF sul duale
def dual(B):
    return (B.T).inv()
def hnf_basis(cols):
    from sympy.matrices.normalforms import hermite_normal_form
    M = Matrix.hstack(*cols)
    den = 1
    for x in M:
        den = den * x.q // __import__("math").gcd(den, x.q)
    H = hermite_normal_form(M * den)
    return H / den
G = []
for p in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=4):
        m = Matrix.zeros(4)
        for i in range(3):
            m[i, p[i]] = s[i]
        m[3, 3] = s[3]
        G.append(m)
duals = [dual(g * B0) for g in G]
Dsum = hnf_basis(duals)
MG = dual(Dsum)
print("det MG:", abs(MG.det()))
D20 = dual(20 * Matrix.eye(4))
K = dual(hnf_basis([Dsum, D20]))
print("det K:", abs(K.det()), "SNF K:", smith_normal_form(K, domain=ZZ).diagonal() if all(x.q == 1 for x in K) else "non intero")
