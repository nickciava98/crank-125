"""W(a) for t = 11 without GKS (5.5): f = eta(11 tau)^11 / eta(tau) = sum a11(n) q^(n+5) is in M_5(Gamma0(11), (-11/.)),
so g = f | U_121, g = sum a11(121m - 5) q^m, is in M_5(Gamma1(11)).  Sturm (index 120, weight 5): g = 0 mod 11 if
b(m) = 0 mod 11 for m <= 50; then g/11 is again integral in the same space, so g = 0 mod 121 if b(m) = 0 mod 121 for
m <= 50.  This script computes b(m) = a11(121m - 5) mod 11^3 for m <= 60 and checks the eta-quotient conditions."""
from fractions import Fraction
M = 60; NN = 121*M; MOD = 11**3
r = {1: -1, 11: 11}; N = 11
print("weight", sum(r.values())/2, "sum d r_d =", sum(d*x for d, x in r.items()), "sum (N/d) r_d =", sum(N//d*x for d, x in r.items()))
from math import gcd
for c in (1, 11):
    order = Fraction(N, 24)*sum(Fraction(gcd(c, d)**2*x, gcd(c, N//c)*c*d) for d, x in r.items())
    print("order at cusp 1/%d:" % c, order)
p = [0]*(NN+1); p[0] = 1
pent = []; k = 1
while True:
    g1, g2 = k*(3*k-1)//2, k*(3*k+1)//2
    if g1 > NN: break
    s = 1 if k % 2 else -1; pent += [(g1, s), (g2, s)]; k += 1
for n in range(1, NN+1):
    acc = 0
    for g, s in pent:
        if g > n: break
        acc += s*p[n-g]
    p[n] = acc % MOD
E = [0]*(NN+1); E[0] = 1
for kk in range(11, NN+1, 11):
    for _ in range(11):
        for i in range(NN, kk-1, -1): E[i] = (E[i] - E[i-kk]) % MOD
def a11(n):
    return sum(p[n-i]*E[i] for i in range(0, n+1, 11)) % MOD
b = [a11(121*m - 5) for m in range(1, M+1)]
print("b(m) = a11(121m-5) mod 1331, m = 1..10:", b[:10])
print("m <= 60 with b(m) != 0 mod 121:", [m for m in range(1, M+1) if b[m-1] % 121])
print("m <= 60 with b(m) != 0 mod 1331:", len([m for m in range(1, M+1) if b[m-1] % 1331]))
