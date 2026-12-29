"""k47: identità di beta (rotazione delle alpha di GKS) in forma simbolica e finita.
Polinomi da k47/polinomi.py (esatti su 71 040 nuclei di taglia <= 1000). alpha_4 = 1 - a0 - a1 - a2 - a3;
beta: (alpha_0..alpha_4) -> (alpha_4, alpha_0, alpha_1, alpha_2, alpha_3)  (common.beta_map).
(1) taglia(beta a) = taglia(a)           identità polinomiale in Q[a]
(2) c1(beta a) - c1(a) = 3 mod 5         c1 = 2r1 - r2 + r3 - 2r4 è lineare: identità in Z[a] mod 5
(3) s(beta a) = s(a) mod 5               s = r0 - sum(r_i^2 - r_i r_{i+1}): identità in F5[a] (polinomio ridotto mod 5,
                                         controllata sui 625 punti di F5^4: un polinomio su F5^4 di grado < 5 per
                                         variabile è nullo sse si annulla ovunque; qui basta il controllo puntuale
                                         perché s mod 5 dipende solo da a mod 5, avendo coefficienti interi)
(4) d = r2 - r3: d(beta a) - d(a) mod 5 come funzione di c1(a)
"""
import itertools
import sympy as sp

a = sp.symbols("a0:4")
a4 = 1 - sum(a)
T = (15*a[0]**2 + 10*a[0]*a[1] + 15*a[0]*a[2] + 20*a[0]*a[3] - 15*a[0] + 10*a[1]**2 + 5*a[1]*a[2] + 15*a[1]*a[3]
     - 10*a[1] + 10*a[2]**2 + 10*a[2]*a[3] - 10*a[2] + 15*a[3]**2 - 15*a[3] + 4)
P = (3*a[0]**2 + 2*a[0]*a[1] + 3*a[0]*a[2] + 4*a[0]*a[3] + 2*a[1]**2 + a[1]*a[2] + 3*a[1]*a[3] + 2*a[2]**2
     + 2*a[2]*a[3] + 3*a[3]**2)
r = [P - 4*a[0] - 3*a[1] - 3*a[2] - 4*a[3] + 2,
     P - 4*a[0] - 2*a[1] - 2*a[2] - 3*a[3] + 1,
     P - 2*a[0] - 2*a[1] - a[2] - 2*a[3],
     P - 2*a[0] - a[1] - 2*a[2] - 2*a[3],
     P - 3*a[0] - 2*a[1] - 2*a[2] - 4*a[3] + 1]
sub = {a[0]: a4, a[1]: a[0], a[2]: a[1], a[3]: a[2]}   # beta: nuovo alpha_k = vecchio alpha_{k-1}
def B(e):
    return sp.expand(e.subs(sub, simultaneous=True))
print("(1) taglia(beta a) - taglia(a) =", sp.expand(B(T) - T))
c1 = 2*r[1] - r[2] + r[3] - 2*r[4]
print("    c1 =", sp.expand(c1), " (lineare)")
dc1 = sp.Poly(sp.expand(B(c1) - c1 - 3), *a)
print("(2) c1(beta a) - c1(a) - 3 ha tutti i coefficienti = 0 mod 5:", all(int(cf) % 5 == 0 for cf in dc1.coeffs()))
s = r[0] - sum(r[i]**2 - r[i]*r[(i + 1) % 5] for i in range(5))
fs = sp.lambdify(a, s); fsb = sp.lambdify(a, B(s))
print("(3) s(beta a) = s(a) mod 5 su tutti i 625 punti di F5^4:",
      all((fsb(*p) - fs(*p)) % 5 == 0 for p in itertools.product(range(5), repeat=4)))
d = r[2] - r[3]
print("    d = r2 - r3 =", sp.expand(d))
fc1 = sp.lambdify(a, c1); fd = sp.lambdify(a, d); fdb = sp.lambdify(a, B(d))
sh = {}
for p in itertools.product(range(5), repeat=4):
    sh.setdefault(fc1(*p) % 5, set()).add((fdb(*p) - fd(*p)) % 5)
print("(4) d(beta a) - d(a) mod 5 in funzione di c1:", {k: sorted(v) for k, v in sorted(sh.items())})
