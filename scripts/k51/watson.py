"""k51: controllo esatto (interi) dell'identita' di Ramanujan-Watson
sum p(25n+24) q^n = 63*5^2 E5^6/E1^7 + 52*5^5 q E5^12/E1^13 + 63*5^7 q^2 E5^18/E1^19 + 6*5^10 q^3 E5^24/E1^25 + 5^12 q^4 E5^30/E1^31
(E_k = (q^k;q^k)_inf) fino a n = L, e della conseguenza mod 5:  p(25n+24)/25 = 3 [q^n] E5^5/E1^2 (mod 5)."""
import sys
L = int(sys.argv[1]); T = 25 * L + 24
p = [0] * (T + 1); p[0] = 1
for n in range(1, T + 1):
    s = 0; k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        if g1 > n: break
        sg = 1 if k % 2 else -1
        s += sg * p[n - g1]
        g2 = k * (3 * k + 1) // 2
        if g2 <= n: s += sg * p[n - g2]
        k += 1
    p[n] = s
def mul(a, b):
    c = [0] * (L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(L + 1 - i): c[i + j] += x * b[j]
    return c
def E(k):
    e = [0] * (L + 1); e[0] = 1
    for m in range(k, L + 1, k):
        for t in range(L, m - 1, -1): e[t] -= e[t - m]
    return e
def powr(a, e):
    r = [1] + [0] * L
    for _ in range(e): r = mul(r, a)
    return r
P = p[:L + 1]  # 1/E1
E5 = E(5)
rhs = [0] * (L + 1)
for j, (c, a, b) in enumerate([(63 * 5**2, 6, 7), (52 * 5**5, 12, 13), (63 * 5**7, 18, 19), (6 * 5**10, 24, 25), (5**12, 30, 31)]):
    term = mul(powr(E5, a), powr(P, b))
    for i in range(L + 1 - j): rhs[i + j] += c * term[i]
lhs = [p[25 * n + 24] for n in range(L + 1)]
print(f"identita' esatta per n <= {L}: {lhs == rhs}")
g = mul(powr(E5, 5), powr(P, 2))
print(f"p(25n+24)/25 = 3[q^n]E5^5/E1^2 mod 5 per n <= {L}: {all((lhs[n] // 25 - 3 * g[n]) % 5 == 0 for n in range(L + 1))}")
