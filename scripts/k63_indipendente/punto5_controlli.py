import cmath
from fractions import Fraction

w = cmath.exp(2j * cmath.pi / 5)

# (lemma N, proof) multiset {s i + j i^2 mod 5} = {c + j u^2}, c = -s^2 (4j)^{-1}
ok = True
for j in range(1, 5):
    for s in range(5):
        c = (-s * s * pow(4 * j, -1, 5)) % 5
        lhs = sorted((s * i + j * i * i) % 5 for i in range(5))
        rhs = sorted((c + j * u * u) % 5 for u in range(5))
        ok &= lhs == rhs
print("multiset {si+ji^2} = c + j{0,1,1,4,4}:", "PASS" if ok else "FAIL")

# psi_j odd on (Z/5)^*, decomposition on odd characters mod 5
exc = {1: {0: 1}, 4: {0: -1}, 2: {0: 1, 2: 1, 3: 1}, 3: {1: 1, 4: 1}}
odd = True
for j in range(1, 5):
    psi = {k: sum(e * w ** (j * v) for v, e in exc[k].items()) for k in range(1, 5)}
    odd &= all(abs(psi[k] + psi[5 - k]) < 1e-12 for k in range(1, 5))
    print("  j=%d psi=" % j, {k: complex(round(psi[k].real, 6), round(psi[k].imag, 6)) for k in psi})
print("psi_j(-k) = -psi_j(k) (=> only odd characters, E_1 exists):", "PASS" if odd else "FAIL")

# (c) q C(q) = eta(5t)^5/eta(t): prod (1-q^{5n})^5/(1-q^n) vs a5(n)
L = 400
def leg5(d):
    r = d % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)
def a5(n):
    m = n + 1
    return sum(leg5(d) * (m // d) for d in range(1, m + 1) if m % d == 0)
s = [1] + [0] * L
for n in range(1, L + 1):
    for _ in range(5):
        if 5 * n <= L:
            for i in range(L, 5 * n - 1, -1):
                s[i] -= s[i - 5 * n]
    for i in range(n, L + 1):
        s[i] += s[i - n]
print("prod (1-q^5n)^5/(1-q^n) == sum a5(n) q^n, n<=%d:" % L, "PASS" if s == [a5(n) for n in range(L + 1)] else "FAIL")

# eta-quotient conditions for eta(5t)^5 eta(t)^-1 at N=5
r = {1: -1, 5: 5}
N = 5
print("sum d r_d =", sum(d * x for d, x in r.items()), " sum (N/d) r_d =", sum(N // d * x for d, x in r.items()),
      " weight =", sum(r.values()) / 2)
for cusp_d in (1, 5):
    from math import gcd
    o = Fraction(N, 24) * sum(Fraction(gcd(cusp_d, d) ** 2 * x, gcd(cusp_d, N // cusp_d) * cusp_d * d) for d, x in r.items())
    print("  order at cusp 1/%d: %s" % (cusp_d, o))

# (a) lattice data: Q(c+v) = |kappa(c)| + 1, w.v = 8, level of 5*A4 with Q=(5/2)|x|^2
v = [Fraction(i - 2, 5) for i in range(5)]
print("(5/2)|v|^2 =", Fraction(5, 2) * sum(x * x for x in v), " w.v =", sum(i * i * v[i] for i in range(5)))
# A4^* glue norms: projections of e_0+..+e_{k-1}, norms k(5-k)/5
glue = [Fraction(k * (5 - k), 5) for k in range(5)]
print("A4* norms mod 2:", glue, "-> Q on (1/25)A4* in (1/625)Z: level 625")

# indices and Sturm bounds
def psl_index(N, H):  # Gamma_H(N) with H subset (Z/N)^*, -1 not in H
    idx0 = N
    for p in (5,):
        if N % p == 0:
            idx0 = idx0 * (p + 1) // p
    phi = N * 4 // 5
    return idx0 * (phi // H) // 2
for N in (625, 15625):
    H = N // 5  # #{d mod N : d = 1 mod 5}
    m = psl_index(N, H)
    print("G=Gamma0(%d) cap Gamma1(5): [PSL2:G]=%d, Sturm k=5: %s" % (N, m, Fraction(5 * m, 12)))
