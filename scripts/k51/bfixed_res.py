"""k51: |B_fixed(M)| per classi di residui (|k| mod 5, |R| mod 5), M = 5j+3: quali pezzi sono multipli di 5?"""
L = 400
def pinv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
P = pinv(L)
E = [0] * (L + 1); E[0] = 1
for k in range(5, L + 1, 5):
    for m in range(L, k - 1, -1): E[m] -= E[m - k]
C = P[:]
for _ in range(5):
    C = [sum(C[i] * E[m - i] for i in range(m + 1)) for m in range(L + 1)]
bad = {}
for M in range(3, L + 1, 5):
    for r1 in range(5):
        s = sum(C[m] * P[M - m] for m in range(r1, M + 1, 5))
        bad.setdefault(r1, []).append(s % 5)
for r1 in range(5):
    print(f"|k| = {r1} mod 5 (|R| = {(3 - r1) % 5}): residui mod 5 per M = 3, 8, ...: {bad[r1][:24]}")
