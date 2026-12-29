"""k51: |A_0| per residuo di |k'| (N = 5K+4, |Q| = N - |k'|, 5 ∤ |Q|; il pezzo |k'| = 4 e' vuoto):
pezzo_r = (1/5) sum_{m = r mod 5} a5(m) p5(N - m). Residui mod 5 dei pezzi, e |B| mod 5 accanto."""
L = 600
def pinv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
def mul(a, b):
    return [sum(a[i] * b[m - i] for i in range(m + 1)) for m in range(len(a))]
P = pinv(L)
E = [0] * (L + 1); E[0] = 1
for k in range(5, L + 1, 5):
    for m in range(L, k - 1, -1): E[m] -= E[m - k]
C = P[:]
for _ in range(5): C = mul(C, E)
P5 = [1] + [0] * L
for _ in range(5): P5 = mul(P5, P)
out = {r: [] for r in range(4)}; Bs = []
for N in range(4, L + 1, 5):
    M = (N - 4) // 5
    for r in range(4):
        s = sum(C[m] * P5[N - m] for m in range(r, N + 1, 5))
        assert s % 5 == 0
        out[r].append((s // 5) % 5)
    Bs.append(sum(C[M - j] * P5[5 * j] for j in range(M + 1)) % 5)
for r in range(4): print(f"pezzo |k'| = {r}: {out[r][:30]}")
print(f"|B| mod 5     : {Bs[:30]}")
