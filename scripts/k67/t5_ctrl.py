"""k67: controllo dello stesso conteggio a t = 5, dove A₀ è quello vero (giri 53–59): |A₀(K)| per K ≤ 4 deve dare
252 045 e 5 851 430 a K = 2, 3 e |A₀| ≡ 4·p(25K+24)/25 (mod 5) (|A₀| ≡ 62x₀, p/25 ≡ 63x₀, Proposizione WB)."""
from math import comb
KMAX = 40; N = 5 * KMAX + 4
def pv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
P = pv(N)
def mul(a, b):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i): c[i + j] += x * b[j]
    return c
E = [0] * (N + 1); E[0] = 1
for k in range(5, N + 1, 5):
    for _ in range(5):
        for m in range(N, k - 1, -1): E[m] -= E[m - k]
A5 = mul(E, P); P5 = P[:]
for _ in range(4): P5 = mul(P5, P)
A0 = mul(A5, [P5[w] // 5 if w % 5 else 0 for w in range(N + 1)])
pf = pv(25 * KMAX + 24)
print("|A0| a K = 2, 3:", A0[14], A0[19])
bad = [K for K in range(KMAX + 1) if (A0[5 * K + 4] - 4 * (pf[25 * K + 24] // 25)) % 5]
print(f"|A0| ≡ 4·p(n)/25 mod 5 per K ≤ {KMAX}: discordanze {bad}")
