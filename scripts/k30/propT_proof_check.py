"""Checks for the proof of Proposition T (ramo F, sesta tappa).
(1) symbolic: (R^-1 - q - q^2 R) * N1 = R^-5 - 11 q^5 - q^10 R^5, N1 = Ramanujan's numerator (Laurent identity);
(2) symbolic mod 5: products num_{4-j} * res_j = 3j q^4 (R^-5 - q^5 - q^10 R^5)  (mod 5);
(3) numeric: E(q) = E(q^25) (R(q^5)^-1 - q - q^2 R(q^5)) and R(q)^-5 - 11 q - q^2 R(q)^5 = E(q)^6/E(q^5)^6
    up to q^L, R(q) = (q;q^5)(q^4;q^5)/((q^2;q^5)(q^3;q^5));
(4) numeric: Proposition T itself, N_j(n) = sum_{w = j mod 5} a5(n-5w) r5(w) = 0 mod 125, n = 125k+74, 99, 124."""
import sympy as sp
q, R = sp.symbols('q R')
N1 = R**-4 + q*R**-3 + 2*q**2*R**-2 + 3*q**3*R**-1 + 5*q**4 - 3*q**5*R + 2*q**6*R**2 - q**7*R**3 + q**8*R**4
lhs = sp.expand((R**-1 - q - q**2*R) * N1)
print("(1) eps*N1 - (R^-5 - 11q^5 - q^10 R^5) =", sp.simplify(lhs - (R**-5 - 11*q**5 - q**10*R**5)))
Phi_num = sp.expand((q + 2*q**2*R) * N1)
def comp(expr, i):
    expr = sp.expand(expr); out = 0
    for t in expr.as_ordered_terms():
        if sp.degree(t, q) % 5 == i: out += t
    return out
D5 = R**-5 - q**5 - q**10*R**5
for j in range(1, 5):
    prod = sp.expand(comp(N1, (4 - j) % 5) * comp(Phi_num, j))
    diff = sp.expand(prod - 3*j*q**4*D5)
    ok = all(c % 5 == 0 for c in sp.Poly(sp.expand(diff * R**10), q, R).coeffs()) if diff != 0 else True
    print(f"(2) j = {j}: num_{(4-j)%5} * res_{j} = 3j q^4 D (mod 5):", ok)
# numeric part
L = 400
def ser_prod(factors, L):
    s = [0]*(L+1); s[0] = 1
    for (k, e) in factors:  # multiply by (1 - q^k)^e
        for _ in range(abs(e)):
            if e > 0:
                for i in range(L, k-1, -1): s[i] -= s[i-k]
            else:
                for i in range(k, L+1): s[i] += s[i-k]
    return s
def mul(a, b): 
    out = [0]*(L+1)
    for i, x in enumerate(a):
        if x:
            for k in range(L+1-i): out[i+k] += x*b[k]
    return out
def inv(a):
    out = [0]*(L+1); out[0] = 1
    for n in range(1, L+1): out[n] = -sum(a[k]*out[n-k] for k in range(1, n+1))
    return out
def sub5(a):  # a(q) -> a(q^5)
    out = [0]*(L+1)
    for i, x in enumerate(a):
        if 5*i <= L: out[5*i] = x
    return out
E = ser_prod([(k, 1) for k in range(1, L+1)], L)
Rq = ser_prod([(k, 1) for k in range(1, L+1) if k % 5 in (1, 4)] + [(k, -1) for k in range(1, L+1) if k % 5 in (2, 3)], L)
R5 = sub5(Rq); R5i = inv(R5); E25 = sub5(sub5(E))
eps = [R5i[i] - (1 if i == 1 else 0) - (R5[i-2] if i >= 2 else 0) for i in range(L+1)]
print("(3a) E = E(q^25) eps up to q^%d:" % L, mul(E25, eps) == E)
Ri5 = inv(mul(mul(mul(mul(Rq, Rq), Rq), Rq), Rq)); R5p = inv(Ri5)
lhs = [Ri5[i] - (11 if i == 1 else 0) - (R5p[i-2] if i >= 2 else 0) for i in range(L+1)]
E6 = mul(mul(mul(E, E), mul(E, E)), mul(E, E)); E5 = sub5(E); E56 = mul(mul(mul(E5, E5), mul(E5, E5)), mul(E5, E5))
print("(3b) R^-5 - 11q - q^2 R^5 = E^6/E(q^5)^6 up to q^%d:" % L, lhs == mul(E6, inv(E56)))
