"""k68 (giro 63, riga 6): la ricerca R₁-lin di C125 per t generico.
R₁(t)(N) = {(κ′, collana di una taglia n con k parti, π)}: κ′ t-nucleo di cariche c, m ∈ ℕ^t rappresentante canonico
(min 0, Σ i mᵢ ≡ 0 mod t, t ∤ k), π partizione qualunque, |κ′| + nk + t|π| = N, t ∤ nk.
Famiglia: L = a·c + j·Q(m) (mod t), a ∈ (ℤ/t)^t con a_{t−1} = 0 (Σc = 0), Q(m) = Σ i² mᵢ: t^t forme, che contengono
α·Σ i² cᵢ + j·Q(m) (C125 per t = 5). Legge congiunta esatta per convoluzione sulle taglie, poi DFT su (ℤ/t)^t
in due primi p ≡ 1 (mod t), p < 2^25 (prodotti < 2^50, niente overflow in int64: RN-001 del giro 63); una forma è equidistribuita ⟺ la somma di caratteri è 0 su tutti i suoi multipli.
Uso: python3 r1lin_t.py t N"""
import sys, itertools, numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
t, N = int(sys.argv[1]), int(sys.argv[2])
D = t ** (t - 1)
# nuclei: istogramma delle cariche c_0..c_{t-2} mod t per taglia
H = np.zeros((N + 1, D), dtype=np.int64)
for size, c in cores_upto(t, N):
    idx = 0
    for x in c[:-1]: idx = idx * t + (x % t)
    H[size, idx] += 1
# collane: cnt[k][a][b] = #{m ∈ ℕ^t : Σm = k, Σ i m ≡ a, Σ i² m ≡ b}
cnt = np.zeros((N + 1, t, t), dtype=object); cnt[0, 0, 0] = 1
for i in range(t):
    new = np.zeros_like(cnt)
    for k in range(N + 1):
        for e in range(k + 1):          # m_i = e
            if k - e < 0: break
            new[k] += np.roll(np.roll(cnt[k - e], (i * e) % t, axis=0), (i * i * e) % t, axis=1)
    cnt = new
neckQ = np.zeros((N + 1, t), dtype=object)       # canonici con k parti, legge di Q
for k in range(1, N + 1):
    if k % t:
        neckQ[k] = cnt[k, 0] - (cnt[k - t, 0] if k >= t else 0)
NT = np.zeros((N + 1, t), dtype=object)          # taglia totale nk (t ∤ nk)
for n in range(1, N + 1):
    for k in range(1, N // n + 1):
        if (n * k) % t: NT[n * k] += neckQ[k]
p = [1] + [0] * N
for k in range(1, N + 1):
    for m in range(k, N + 1): p[m] += p[m - k]
W = np.zeros((N + 1, t), dtype=object)
for u in range(N + 1):
    for r in range(u // t + 1): W[u] += NT[u - t * r] * p[r]
J = np.zeros((D, t), dtype=object)
for s in range(N + 1):
    if H[s].any():
        nz = np.nonzero(H[s])[0]
        for idx in nz: J[idx] += int(H[s, idx]) * W[N - s]
tot = int(sum(int(x) for x in J.ravel()))
print(f"t={t} N={N}: |R₁| = {tot}, mod t = {tot % t}", flush=True)
def isprime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
zero = None
for q in primes:
    g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
    w = pow(g, (q - 1) // t, q)
    Fm = np.array([[pow(w, (i * j) % t, q) for j in range(t)] for i in range(t)], dtype=np.int64)
    A = np.array([[int(x) % q for x in row] for row in J], dtype=np.int64).reshape((t,) * t)
    for ax in range(t):
        A = np.moveaxis(A, ax, 0)
        sh = A.shape; A = (Fm @ A.reshape(t, -1) % q).reshape(sh)
        A = np.moveaxis(A, 0, ax)
    z = (A == 0)
    zero = z if zero is None else (zero & z)
print("zeri delle somme di caratteri (due primi):", int(zero.sum()) - 0, flush=True)
good = []
for v in itertools.product(range(t), repeat=t):
    if not any(v): continue
    if all(zero[tuple((u * x) % t for x in v)] for u in range(1, t)):
        good.append(v)
print("forme equidistribuite (a_0..a_{t-2}, j):", len(good))
sq = tuple((i * i) % t for i in range(t))
for v in good[:40]: print("  ", v)
# confronto con α·Σ i² cᵢ + j Q(m) (normalizzato con a_{t-1} = 0)
fam = set()
for al in range(1, t):
    for j in range(1, t):
        a = [(al * (sq[i] - sq[t - 1])) % t for i in range(t - 1)]
        fam.add(tuple(a) + (j,))
print("forme α·Q(c) + j·Q(m) fra le equidistribuite:", len(fam & set(good)), "su", len(fam))
