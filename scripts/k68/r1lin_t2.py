"""k68 (giro 63, riga 6): famiglia 𝓛₇⁺ = {a·c + j·Q(m) + u·ν + v·k mod t} su R₁(t)(N) (come r1lin_t.py, più la taglia ν
e il numero di parti k della collana): t^(t+2) forme. Aritmetica in due primi p ≡ 1 (mod t), p < 2^25.
Uso: python3 r1lin_t2.py t N"""
import sys, itertools, numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
t, N = int(sys.argv[1]), int(sys.argv[2])
D = t ** (t - 1)
H = np.zeros((N + 1, D), dtype=np.int64)
for size, c in cores_upto(t, N):
    idx = 0
    for x in c[:-1]: idx = idx * t + (x % t)
    H[size, idx] += 1
cnt = np.zeros((N + 1, t, t), dtype=object); cnt[0, 0, 0] = 1
for i in range(t):
    new = np.zeros_like(cnt)
    for k in range(N + 1):
        for e in range(k + 1):
            new[k] += np.roll(np.roll(cnt[k - e], (i * e) % t, axis=0), (i * i * e) % t, axis=1)
    cnt = new
neckQ = np.zeros((N + 1, t), dtype=object)
for k in range(1, N + 1):
    if k % t: neckQ[k] = cnt[k, 0] - (cnt[k - t, 0] if k >= t else 0)
NT = np.zeros((N + 1, t, t, t), dtype=object)       # [nk][Q][ν mod t][k mod t]
for n in range(1, N + 1):
    for k in range(1, N // n + 1):
        if (n * k) % t: NT[n * k, :, n % t, k % t] += neckQ[k]
p = [1] + [0] * N
for k in range(1, N + 1):
    for m in range(k, N + 1): p[m] += p[m - k]
W = np.zeros((N + 1, t, t, t), dtype=object)
for u in range(N + 1):
    for r in range(u // t + 1): W[u] += NT[u - t * r] * p[r]
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
zero = None
for q in primes:
    Wq = np.array([[int(x) % q for x in W[N - s].ravel()] for s in range(N + 1)], dtype=np.int64)   # (s, t^3)
    J = (H.T % q) @ Wq % q                                    # (D, t^3), somme < 133·2^50
    g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
    w = pow(g, (q - 1) // t, q)
    Fm = np.array([[pow(w, (i * j) % t, q) for j in range(t)] for i in range(t)], dtype=np.int64)
    A = J.reshape((t,) * (t + 2))
    for ax in range(t + 2):
        A = np.moveaxis(A, ax, 0); sh = A.shape
        A = (Fm @ A.reshape(t, -1) % q).reshape(sh); A = np.moveaxis(A, 0, ax)
    zero = (A == 0) if zero is None else (zero & (A == 0))
    del A, J
print(f"t={t} N={N}: zeri delle somme di caratteri (due primi): {int(zero.sum())}", flush=True)
good = []
for v in zip(*np.nonzero(zero)):
    if not any(v): continue
    if all(zero[tuple((u * x) % t for x in v)] for u in range(1, t)): good.append(tuple(int(x) for x in v))
print("forme equidistribuite (a_0..a_{t-2}, j, u, v):", len(good))
print("con u = v = 0:", sum(1 for g in good if g[-2:] == (0, 0)), "; con (u, v) ≠ 0:", sum(1 for g in good if g[-2:] != (0, 0)))
for g in good[:20]: print("  ", g)
