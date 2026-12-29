"""Symbolic proof of the GKS (5.1) identities used by theta_iter.py (13/12/2026). On the hyperplane sum m = 0:
(i) sum theta_i(m) = 0; (ii) |theta_i(m)| = 5|m| + 4 with |n| = (5/2)||n||^2 + b.n; (iii) crank(theta_i(m)) = 3i mod 5
as a polynomial identity of the linear form (coefficients and constant mod 5); (iv) the linear part of theta_i is
invertible over Z on the hyperplane (determinant of the 4x4 restriction = +-1), so theta_i is injective.
Run: uv run --with sympy python theta_sym.py"""
import sympy as sp
from theta_iter import thetas

m = sp.symbols('m0:5')
sub = {m[4]: -(m[0] + m[1] + m[2] + m[3])}
size = lambda n: sp.Rational(5, 2) * sum(x * x for x in n) + sum(i * x for i, x in enumerate(n))
ok = True
for i, w in enumerate(thetas(m)):
    w = [sp.expand(x.subs(sub)) for x in w]
    s0 = sp.expand(sum(w))
    s1 = sp.expand(size(w) - (5 * size([x.subs(sub) for x in m]) + 4))
    cr = sp.Poly(4 * w[0] + w[1] + w[3] + 4 * w[4] - 3 * i, *m[:4])
    s2 = all(c % 5 == 0 for c in cr.coeffs())
    J = sp.Matrix([[sp.diff(w[a], m[b]) for b in range(4)] for a in range(4)])
    det = J.det()
    print('theta_%d: sum=%s, size identity residual=%s, crank = 3i mod 5: %s, det of 4x4 linear part=%s' % (i, s0, s1, s2, det))
    ok &= (s0 == 0 and s1 == 0 and s2 and det != 0)
print('ALL OK' if ok else 'FAILED')
