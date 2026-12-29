"""k53 (RN-003 di adversarial review, giro 54): le identita' (i) dissezione di 1/E e (ii) Ramanujan u^-1 - 11 - u = E(q)^6/(q E(q^5)^6)
controllate in interi ESATTI (int di Python, nessuna riduzione modulare) fino a q^L. R(q) come in teoT_check.py."""
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 400
def mul(a, b):
    c = [0] * (L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(L + 1 - i):
                if b[j]: c[i + j] += x * b[j]
    return c
def inv(a):
    assert a[0] == 1
    b = [0] * (L + 1); b[0] = 1
    for n in range(1, L + 1): b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
    return b
def prod_res(res, step=1):
    a = [0] * (L + 1); a[0] = 1
    for n in range(1, L // step + 1):
        if res is None or n % 5 in res:
            k = step * n
            for m in range(L, k - 1, -1): a[m] -= a[m - k]
    return a
def pw(a, k):
    r = [1] + [0] * L
    for _ in range(k): r = mul(r, a)
    return r
def sh(a, k): return [0] * k + a[:L + 1 - k]
E1, E5, E25 = prod_res(None, 1), prod_res(None, 5), prod_res(None, 25)
def R(step): return mul(prod_res({1, 4}, step), inv(prod_res({2, 3}, step)))
R5 = R(5); R5i = inv(R5)
terms = [(0, -4, 1), (1, -3, 1), (2, -2, 2), (3, -1, 3), (4, 0, 5), (5, 1, -3), (6, 2, 2), (7, 3, -1), (8, 4, 1)]
S = [0] * (L + 1)
for e, k, c in terms:
    t = sh(pw(R5 if k > 0 else R5i, abs(k)), e)
    S = [x + c * y for x, y in zip(S, t)]
lhs = mul(mul(pw(E25, 5), inv(pw(E5, 6))), S)
print(f"(i)  dissezione di 1/E, interi esatti fino a q^{L}:", lhs == inv(E1), " max |coef| =", max(abs(x) for x in lhs))
R1 = R(1); R1_5 = pw(R1, 5)
u = sh(R1_5, 1)
lhs2 = [x - y - z for x, y, z in zip(inv(R1_5), sh([11] + [0] * L, 1), sh(u, 1))]
rhs2 = mul(pw(E1, 6), inv(pw(E5, 6)))
print(f"(ii) R^-5 - 11q - q^2 R^5 = E1^6/E5^6, interi esatti fino a q^{L}:", lhs2 == rhs2, " max |coef| =", max(abs(x) for x in rhs2))
