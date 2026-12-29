"""k51: |A_b| mod 5 e |B| mod 5 per n = 25K+24 fino a 5*Nmax+4, in aritmetica mod 5^3 (bastano i residui).
A_0 = (1/5) [q^N] C(q) (P5(q) - P5_0(q)) (le 5 classi mu sono uguali per la rotazione dei componenti),
B = [q^M] C(q) P5_0^{(1/5)}(q); C = (q^5;q^5)^5/(q;q), P5 = 1/(q;q)^5. Si tiene tutto mod 625 (la divisione per 5
di A_0 richiede un fattore in piu')."""
import sys
Nmax = int(sys.argv[1]); MOD = 625
def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, n + 1 - i):
                c[i + j] = (c[i + j] + x * b[j]) % MOD
    return c
def pinv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1):
            p[m] = (p[m] + p[m - k]) % MOD
    return p
def euler5(n):
    e = [0] * (n + 1); e[0] = 1
    for k in range(5, n + 1, 5):
        for m in range(n, k - 1, -1):
            e[m] = (e[m] - e[m - k]) % MOD
    return e
P = pinv(Nmax)
E5 = euler5(Nmax); C = P[:]
for _ in range(5):
    C = mul(C, E5, Nmax)
P5 = [1] + [0] * Nmax
for _ in range(5):
    P5 = mul(P5, P, Nmax)
Pnot = [x if i % 5 else 0 for i, x in enumerate(P5)]
A5 = mul(C, Pnot, Nmax)  # = 5 |A_0|  mod 625
P5_0s = [P5[5 * j] for j in range(Nmax // 5 + 1)]
Bs = mul(C[:Nmax // 5 + 1], P5_0s, Nmax // 5)
rows = []; viol = 0; tg = 0
for N in range(4, Nmax + 1, 5):  # n = 5N+4 = 25K+24  <=> N = 4 mod 5
    n = 5 * N + 4; M = (n - 24) // 25
    assert A5[N] % 5 == 0
    A = (A5[N] // 5) % 5; B = Bs[M] % 5
    target = (A + B) % 5 == 0   # 125 | p(n)  <=>  5 | |A_b| + |B|
    if A != (2 * B) % 5: viol += 1
    if target: tg += 1
    rows.append((n, A, B))
print(f"n = 25K+24 <= {5 * Nmax + 4}: {len(rows)} valori; |A_b| != 2|B| mod 5 in {viol} casi; bersagli (125 | p(n)): {tg}")
print("primi 30 (n, |A_b| mod 5, |B| mod 5):", rows[:30])
