"""k47: prova della formula di r. Per ogni partizione lambda, con c le cariche dell'abaco (ctk.abacus, B = 5*ceil(m/5)):
  R(z) = sum_{celle} z^{contenuto} = z/(z-1) * sum_i (z^{x_i} - z^{-i}),  x_i = lambda_i - i,  i = 1..B,
e per z^5 = 1, z != 1: sum_i z^{x_i} = sum_r c_r z^r (beta_i = x_i + B, B = 0 mod 5) e sum_i z^{-i} = 0, quindi
  r_k = (|lambda| + l_k(c)) / 5,   l_k(c) = sum_{j=1..4} z^{-jk} z^j/(z^j - 1) sum_r c_r z^{jr}   (z = e^{2 pi i/5}).
(1) coefficienti razionali di l_k; (2) controllo su tutte le partizioni di n <= 30; (3) in coordinate alpha
(c = sum alpha_i V_i) la formula coincide come polinomio con quella interpolata in k47/polinomi.py."""
import cmath
import sys
from fractions import Fraction
import sympy as sp
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk

z = cmath.exp(2j * cmath.pi / 5)
L = [[0] * 5 for _ in range(5)]          # L[k][r]: coefficiente di c_r in l_k
for k in range(5):
    for r in range(5):
        v = sum(z ** (-j * k) * z ** j / (z ** j - 1) * z ** (j * r) for j in range(1, 5))
        assert abs(v.imag) < 1e-9
        L[k][r] = Fraction(round(v.real * 5), 5)
        assert abs(float(L[k][r]) - v.real) < 1e-9
print("(1) l_k(c) = sum_r L[k][r] c_r, L =", [[str(x) for x in row] for row in L])
bad = 0; tot = 0
for n in range(31):
    for lam in ctk.parts(n):
        lam = list(lam); c, _ = ctk.abacus(lam, 5); r = ctk.rvec(lam, 5)
        for k in range(5):
            if Fraction(n) + sum(L[k][q] * c[q] for q in range(5)) != 5 * r[k]: bad += 1
        tot += 1
print(f"(2) partizioni di n <= 30: {tot}, violazioni: {bad}")
a = sp.symbols("a0:4"); al = list(a) + [1 - sum(a)]
V = [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0), (0, 0, 0, 1, -1), (1, 1, 0, -1, -1)]
cs = [sum(al[i] * V[i][q] for i in range(5)) for q in range(5)]
# taglia del nucleo: GKS (2.3) |kappa| = (5/2)|c|^2 + sum q c_q
T = sp.Rational(5, 2) * sum(x**2 for x in cs) + sum(q * cs[q] for q in range(5))
P = (3*a[0]**2 + 2*a[0]*a[1] + 3*a[0]*a[2] + 4*a[0]*a[3] + 2*a[1]**2 + a[1]*a[2] + 3*a[1]*a[3] + 2*a[2]**2
     + 2*a[2]*a[3] + 3*a[3]**2)
rint = [P - 4*a[0] - 3*a[1] - 3*a[2] - 4*a[3] + 2, P - 4*a[0] - 2*a[1] - 2*a[2] - 3*a[3] + 1, P - 2*a[0] - 2*a[1] - a[2] - 2*a[3],
        P - 2*a[0] - a[1] - 2*a[2] - 2*a[3], P - 3*a[0] - 2*a[1] - 2*a[2] - 4*a[3] + 1]
diff = [sp.expand((T + sum(sp.Rational(L[k][q].numerator, L[k][q].denominator) * cs[q] for q in range(5))) / 5 - rint[k]) for k in range(5)]
print("(3) formula dimostrata - formula interpolata, per k = 0..4:", diff)
print("    taglia GKS in alpha:", sp.expand(T))
