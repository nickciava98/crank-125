"""k70 (giro 64, riga 6): famiglia 𝓛_t^(D) su R₁(t)(N) = {(κ′ t-nucleo, collana canonica di t-uple di una taglia ν con k
parti, t ∤ νk, π qualunque) : |κ′| + νk + t|π| = N}:
  s = Σ_{e=1..D} a_e·M_e(c) + j·Q(m) + u·ν + v·k  (mod t),   M_e(c) = Σ_i i^e c_i (momenti delle cariche del nucleo).
Con D = t − 1 i momenti generano ogni forma lineare nelle cariche (Vandermonde), quindi 𝓛_t^(t−1) = 𝓛_t⁺ di k68.
t^(D+3) − 1 forme. Somme di caratteri esatte modulo due primi p ≡ 1 (mod t), p < 2^25 (prodotti < 2^50 in int64);
una somma non nulla mod p è non nulla in ℤ[ζ_t]. Uso: python3 r1poly.py t N D"""
import sys, itertools, numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
t, N, Dg = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Dc = t ** Dg
H = np.zeros((N + 1, Dc), dtype=np.int64)
ncores = 0
for size, c in cores_upto(t, N):
    idx = 0
    for e in range(1, Dg + 1): idx = idx * t + (sum(pow(i, e, t) * x for i, x in enumerate(c)) % t)
    H[size, idx] += 1; ncores += 1
cnt = np.zeros((N + 1, t, t), dtype=object); cnt[0, 0, 0] = 1        # [k][Σ i m_i][Σ i² m_i] su ℕ^t
for i in range(t):
    new = np.zeros_like(cnt)
    for k in range(N + 1):
        for e in range(k + 1):
            new[k] += np.roll(np.roll(cnt[k - e], (i * e) % t, axis=0), (i * i * e) % t, axis=1)
    cnt = new
neckQ = np.zeros((N + 1, t), dtype=object)
for k in range(1, N + 1):
    if k % t: neckQ[k] = cnt[k, 0] - (cnt[k - t, 0] if k >= t else 0)
NT = np.zeros((N + 1, t, t, t), dtype=object)                         # [νk][Q][ν mod t][k mod t]
for nu in range(1, N + 1):
    for k in range(1, N // nu + 1):
        if (nu * k) % t: NT[nu * k, :, nu % t, k % t] += neckQ[k]
p = [1] + [0] * N
for k in range(1, N + 1):
    for m in range(k, N + 1): p[m] += p[m - k]
W = np.zeros((N + 1, t, t, t), dtype=object)
for u in range(N + 1):
    for r in range(u // t + 1): W[u] += NT[u - t * r] * p[r]
tot = sum(int(H[s].sum()) * int(W[N - s].sum()) for s in range(N + 1))
print(f"t={t} N={N} D={Dg}: nuclei {ncores}, |R1(t)(N)| = {tot}, mod t = {tot % t}", flush=True)
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
zero = None
for q in primes:
    Wq = np.array([[int(x) % q for x in W[N - s].ravel()] for s in range(N + 1)], dtype=np.int64)
    J = np.zeros((Dc, t ** 3), dtype=np.int64)
    Hq = H % q
    for s in range(N + 1):                                    # somma per taglia, riduzione a ogni passo (niente overflow)
        if Hq[s].any(): J = (J + np.outer(Hq[s], Wq[s]) % q) % q
    g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
    w = pow(g, (q - 1) // t, q)
    Fm = np.array([[pow(w, (i * j) % t, q) for j in range(t)] for i in range(t)], dtype=np.int64)
    A = J.reshape((t,) * (Dg + 3)); del J
    for ax in range(Dg + 3):
        A = np.moveaxis(A, ax, 0); sh = A.shape
        B = A.reshape(t, -1); R = np.zeros_like(B)
        for i in range(t):                                    # riga per riga: termini < 2^50, somma di t termini ridotti
            acc = np.zeros(B.shape[1], dtype=np.int64)
            for j in range(t): acc = (acc + Fm[i, j] * B[j]) % q
            R[i] = acc
        A = np.moveaxis(R.reshape(sh), 0, ax)
    z = (A == 0)
    zero = z if zero is None else (zero & z)
    del A
    print(f"  primo {q}: zeri {int(z.sum())}", flush=True)
print(f"t={t} N={N} D={Dg}: zeri delle somme di caratteri (due primi): {int(zero.sum())} su {t ** (Dg + 3)}", flush=True)
good = []
for v in zip(*np.nonzero(zero)):
    if not any(v): continue
    if all(zero[tuple((u * x) % t for x in v)] for u in range(1, t)): good.append(tuple(int(x) for x in v))
print("forme equidistribuite (a_1..a_D, j, u, v):", len(good))
print("con u = v = 0:", sum(1 for g in good if g[-2:] == (0, 0)))
for g in good[:20]: print("  ", g)
