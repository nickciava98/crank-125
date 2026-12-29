"""k53: riformulazione della relazione F9 = 2F4, F14 = -F4 (mod 5) sui bersagli in termini di u = q R(q)^5.
(1) normalizzazione: R(q) = prod (1-q^{5n-1})(1-q^{5n-4}) / ((1-q^{5n-2})(1-q^{5n-3})) soddisfa
    E(q) = E(q^25) (R(q^5)^-1 - q - q^2 R(q^5))  [controllo];
(2) enunciato equivalente: le parti di residuo 4 (mod 5) di (1+2u)^6 (u-2) u^-4 E(q)^4 e di (1+2u)^6 (u-2) u^-3 E(q)^4
    sono = 0 (mod 5) (le potenze negative di u: u^-1 = q^-1 R^-5, si lavora con q^4 u^-4 = R^-20 e q^3 u^-3 = R^-15)."""
import numpy as np, sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 600
MOD = 5 ** 6
def mul(a, b): return np.convolve(a, b)[:L+1] % MOD
def inv(a):
    b = np.zeros(L+1, dtype=np.int64); b[0] = pow(int(a[0]), -1, MOD)
    for n in range(1, L+1): b[n] = (-b[0] * int(np.dot(a[1:n+1], b[n-1::-1]))) % MOD
    return b
def fac(e, step=1):  # prod (1 - q^{step*n})
    a = np.zeros(L+1, dtype=np.int64); a[0] = 1
    for n in range(1, L // step + 1):
        k = step * n; a[k:] = (a[k:] - a[:L+1-k]) % MOD
    return a
def prod_res(res, step=1):  # prod_{n: n mod 5 in res} (1 - q^{step n})
    a = np.zeros(L+1, dtype=np.int64); a[0] = 1
    for n in range(1, L // step + 1):
        if n % 5 in res:
            k = step * n; a[k:] = (a[k:] - a[:L+1-k]) % MOD
    return a
def R(step):
    return mul(prod_res({1, 4}, step), inv(prod_res({2, 3}, step)))
E1 = fac(1); E25 = fac(1, 25)
R5 = R(5)
rhs = (inv(R5) - np.eye(1, L+1, 1, dtype=np.int64)[0] - np.concatenate([[0, 0], R5[:L-1]])) % MOD
rhs = mul(E25, rhs)
print("(1) E(q) = E(q^25)(R(q^5)^-1 - q - q^2 R(q^5)):", bool(((rhs - E1) % MOD == 0).all()))
R1 = R(1); Ri = inv(R1)
def pw(a, k):
    r = np.zeros(L+1, dtype=np.int64); r[0] = 1
    for _ in range(k): r = mul(r, a)
    return r
R5p = pw(R1, 5); u = np.concatenate([[0], R5p[:L]])  # u = q R^5
one = np.zeros(L+1, dtype=np.int64); one[0] = 1
A = pw((one + 2 * u) % MOD, 6); A = mul(A, (u - 2 * one) % MOD); A = mul(A, pw(E1, 4))
X4 = mul(A, pw(Ri, 20))   # = q^4 u^-4 * (...)  -> parte di residuo 4 di u^-4(...) = parte di residuo 3 (q^4 sposta di 4)
X3 = mul(A, pw(Ri, 15))   # = q^3 u^-3 * (...)
# u^-4 (...) ha parte di residuo 4  <=>  q^4 u^-4 (...) ha parte di residuo 4+4 = 3 ; q^3 u^-3: 4+3 = 7 = 2
b1 = int((X4[3::5] % 5 != 0).sum()); b2 = int((X3[2::5] % 5 != 0).sum())
print(f"(2) L={L}: coefficienti non nulli mod 5 -- residuo 4 di u^-4(1+2u)^6(u-2)E^4: {b1}; di u^-3(...): {b2}")
c1 = int((X4[0::5] % 5 != 0).sum())
print(f"    controllo negativo (stessa serie, residuo 0 invece di 4): {c1} non nulli")
