"""Explore: X_k(q) = sum_n c_k(5n+4) q^n / 5, c_k = coefficients of C(q)^k, C = (q^5;q^5)^5/(q;q) (5-cores).
For k = 1 GKS: X_1 = C.  Write X_k / X_k(0) = prod (1 - q^m)^{-e_m} and print the exponents e_m (eta-quotient test)."""
import sys
from fractions import Fraction
M = int(sys.argv[2]) if len(sys.argv) > 2 else 60
k = int(sys.argv[1])
L = 5 * M + 5
def series_C(L):
    num = [0]*(L+1); num[0] = 1
    for m in range(1, L//5+1):
        for _ in range(5):
            for i in range(L, 5*m-1, -1): num[i] -= num[i-5*m]
    for m in range(1, L+1):
        for i in range(m, L+1): num[i] += num[i-m]
    return num
def mul(a, b, L):
    out = [0]*(L+1)
    for i, x in enumerate(a[:L+1]):
        if x:
            for j in range(L+1-i): out[i+j] += x*b[j]
    return out
C = series_C(L); P = [1]+[0]*L
for _ in range(k): P = mul(P, C, L)
X = [P[5*n+4] for n in range(M+1)]
print("c_k(5n+4) mod 5:", [x % 5 for x in X[:20]])
print("c_k(5n+4) mod 25:", [x % 25 for x in X[:20]])
if all(x % 5 == 0 for x in X):
    Y = [x//5 for x in X]
    print("Y = X/5:", Y[:12])
    # exponents: Y/Y0 = prod (1-q^m)^{-e_m}
    c0 = Y[0]; f = [Fraction(y, c0) for y in Y]
    e = []
    cur = f[:]
    for m in range(1, M+1):
        em = cur[m]  # coefficient of q^m after dividing out previous factors equals e_m
        e.append(em)
        # divide cur by (1-q^m)^{-em}: multiply by (1-q^m)^{em} -- only integer em handled
        if em.denominator != 1:
            print("non-integer exponent at", m, em); break
        E = int(em)
        for _ in range(abs(E)):
            if E > 0:
                for i in range(M, m-1, -1): cur[i] -= cur[i-m]
            else:
                for i in range(m, M+1): cur[i] += cur[i-m]
    print("exponents e_m (m = 1..):", [str(x) for x in e[:40]])
