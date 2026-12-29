"""k53: controlli delle identita' usate nella prova del Teorema T (ramo F, giro 54), con R(q) = prod (1-q^{5n-1})(1-q^{5n-4})
/ ((1-q^{5n-2})(1-q^{5n-3})), u = q R(q)^5:
 (i)  1/E(q) = E(q^25)^5/E(q^5)^6 (R^-4 + qR^-3 + 2q^2R^-2 + 3q^3R^-1 + 5q^4 - 3q^5R + 2q^6R^2 - q^7R^3 + q^8R^4), R = R(q^5)  [qui modulo 5^8; in interi esatti: teoT_exact.py];
 (ii) Ramanujan: u^-1 - 11 - u = E(q)^6 / (q E(q^5)^6)  [qui modulo 5^8, si moltiplica per q; esatta in teoT_exact.py];
 (iii) mod 5: E(q) = - E(q^5)^5 q u^-1 (u-2)^2, (1+2u) = 2(u-2), Psi^6 = 4 E5^48 q^4 u^-4 (u-2)^14 con Psi = (1+2u) E5^5/E1;
 (iv) pesi W_T per pezzo r = |k'| mod 5 e totale: W . (1, 2, 4) = 0 (mod 5)."""
import numpy as np, itertools
L = 400; MOD = 5 ** 8
def mul(a, b): return np.convolve(a, b)[:L+1] % MOD
def inv(a):
    b = np.zeros(L+1, dtype=np.int64); b[0] = pow(int(a[0]), -1, MOD)
    for n in range(1, L+1): b[n] = (-b[0] * int(np.dot(a[1:n+1], b[n-1::-1]))) % MOD
    return b
def prod_res(res, step=1):
    a = np.zeros(L+1, dtype=np.int64); a[0] = 1
    for n in range(1, L // step + 1):
        if res is None or n % 5 in res:
            k = step * n; a[k:] = (a[k:] - a[:L+1-k]) % MOD
    return a
def R(step): return mul(prod_res({1, 4}, step), inv(prod_res({2, 3}, step)))
def sh(a, k): return np.concatenate([np.zeros(k, dtype=np.int64), a[:L+1-k]]) if k >= 0 else np.concatenate([a[-k:], np.zeros(-k, dtype=np.int64)])
def pw(a, k):
    r = np.zeros(L+1, dtype=np.int64); r[0] = 1
    for _ in range(k): r = mul(r, a)
    return r
E1, E5, E25 = prod_res(None, 1), prod_res(None, 5), prod_res(None, 25)
R5 = R(5); R5i = inv(R5)
terms = [(0, -4, 1), (1, -3, 1), (2, -2, 2), (3, -1, 3), (4, 0, 5), (5, 1, -3), (6, 2, 2), (7, 3, -1), (8, 4, 1)]
S = np.zeros(L+1, dtype=np.int64)
for e, k, c in terms: S = (S + c * sh(pw(R5 if k > 0 else R5i, abs(k)), e)) % MOD
lhs = mul(mul(pw(E25, 5), inv(pw(E5, 6))), S)
print("(i)  dissezione di 1/E:", bool(((lhs - inv(E1)) % MOD == 0).all()))
R1 = R(1); u = sh(pw(R1, 5), 1)           # u = q R^5
# (ii) moltiplicata per q: 1 - 11 q - q u  = E1^6 / E5^6 * ... : q(u^-1 - 11 - u) = R^-5 - 11 q - q u
lhs2 = (inv(pw(R1, 5)) - 11 * sh(np.eye(1, L+1, 0, dtype=np.int64)[0], 1) - sh(u, 1)) % MOD
rhs2 = mul(pw(E1, 6), inv(pw(E5, 6)))
print("(ii) Ramanujan u^-1 - 11 - u = E1^6/(q E5^6):", bool(((lhs2 - rhs2) % MOD == 0).all()))
# (iii) mod 5, tutto moltiplicato per q (per evitare u^-1): q E1 * ... ; E1 = -E5^5 q u^-1 (u-2)^2  <=>  E1 * u = -E5^5 q (u-2)^2
one = np.eye(1, L+1, 0, dtype=np.int64)[0]
a = mul(E1, u); b = (-mul(pw(E5, 5), sh(pw((u - 2 * one) % MOD, 2), 1))) % MOD
print("(iii) E1 u = -E5^5 q (u-2)^2 (mod 5):", bool(((a - b) % 5 == 0).all()))
Psi = mul((one + 2 * u) % MOD, mul(pw(E5, 5), inv(E1)))
a = mul(pw(Psi, 6), pw(u, 4)); b = (4 * mul(pw(E5, 48), sh(pw((u - 2 * one) % MOD, 14), 4))) % MOD
print("     Psi^6 u^4 = 4 E5^48 q^4 (u-2)^14 (mod 5):", bool(((a - b) % 5 == 0).all()))
c = [1, 1, 2, 3]; W = {}
for prof in itertools.product(range(4), repeat=6):
    if sum(prof) % 5 != 4 or sum(i * prof[1+i] for i in range(5)) % 5: continue
    w = int(np.prod([c[x] for x in prof])); key = (prof[0], sum(prof))
    W[key] = (W.get(key, 0) + w) % 5
for r in range(4):
    v = [W.get((r, T), 0) for T in (4, 9, 14)]
    print(f"(iv) pezzo r={r}: W = {v}, W.(1,2,4) mod 5 = {(v[0] + 2*v[1] + 4*v[2]) % 5}")
v = [sum(W.get((r, T), 0) for r in range(4)) % 5 for T in (4, 9, 14)]
print(f"     totale: W = {v}, W.(1,2,4) mod 5 = {(v[0] + 2*v[1] + 4*v[2]) % 5}")
