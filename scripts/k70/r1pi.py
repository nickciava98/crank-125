"""k70 (giro 64, riga 6): una quarta coordinata su R₁ (forma semplificata di C125, π qualunque) al livello 625,
con statistiche di π.  R₁(N) = {(κ′ 5-nucleo, collana canonica (ν, m) con k parti, 5 ∤ νk, π partizione qualunque) :
|κ′| + νk + 5|π| = N}.  Coordinate mod 5 (11): c₁..c₄ (cariche di κ′; c₀ = −Σ), ν, k, Q(m) = Σ i² mᵢ della collana,
e quattro statistiche di π: λ₁ (parte massima), ℓ (numero di parti; rank = λ₁ − ℓ), crank di Andrews–Garvan, lato del
quadrato di Durfee.  Famiglia: tutte le forme lineari mod 5 nelle 11 coordinate (5¹¹ − 1).
Somme di caratteri esatte modulo due primi p ≡ 1 (mod 5), p < 2²⁵: una somma non nulla mod p è non nulla in ℤ[ζ₅].
Poi, per ognuna delle 16 forme L₀ = α·Q(c) + j·Q(m) di C125: le L′ con (L₀, L′) equidistribuita in (ℤ/5)², cioè
L′ + a·L₀ negli zeri per ogni a (il insieme degli zeri è chiuso per multipli: coniugati di Galois).
Uso: python3 r1pi.py N"""
import sys, itertools, numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
t = 5
N = int(sys.argv[1]); R = N // t
Hc = np.zeros((N + 1, t ** 4), dtype=np.int64)
for size, c in cores_upto(t, N):
    idx = 0
    for x in c[1:]: idx = idx * t + (x % t)
    Hc[size, idx] += 1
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
Hn = np.zeros((N + 1, t, t, t), dtype=object)        # [νk][ν][k][Q]
for nu in range(1, N + 1):
    for k in range(1, N // nu + 1):
        if (nu * k) % t: Hn[nu * k, nu % t, k % t, :] += neckQ[k]
def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for f in range(min(n, mx), 0, -1):
        for rest in parts(n - f, f): yield (f,) + rest
def crank(lam):
    w = lam.count(1)
    if w == 0: return lam[0] if lam else 0
    return sum(1 for x in lam if x > w) - w
def durfee(lam): return sum(1 for i, x in enumerate(lam) if x >= i + 1)
Hp = np.zeros((R + 1, t, t, t, t), dtype=object)
for r in range(R + 1):
    for lam in parts(r):
        l1 = lam[0] if lam else 0
        Hp[r, l1 % t, len(lam) % t, crank(lam) % t, durfee(lam) % t] += 1
tot = 0
G = np.zeros((N + 1, t ** 3, t ** 4), dtype=object)   # (neck ⊗ π) per taglia w = νk + 5r
for w in range(N + 1):
    for r in range(min(R, w // t) + 1):
        u = w - t * r
        if Hn[u].any(): G[w] += np.outer(Hn[u].ravel(), Hp[r].ravel())
tot = sum(int(Hc[s].sum()) * int(G[N - s].sum()) for s in range(N + 1))
print(f"N={N} (n={5 * N + 4}): |R1| = {tot}, mod 25 = {tot % 25}", flush=True)
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
D = 11
zero = None
for q in primes:
    Gq = np.array([[[int(x) % q for x in row] for row in G[N - s]] for s in range(N + 1)], dtype=np.int64).reshape(N + 1, -1)
    J = (Hc.T % q) @ Gq % q                                   # somme < 120·2^50 < 2^63
    g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
    w = pow(g, (q - 1) // t, q)
    Fm = np.array([[pow(w, (i * j) % t, q) for j in range(t)] for i in range(t)], dtype=np.int64)
    A = J.reshape((t,) * D); del J
    for ax in range(D):
        A = np.moveaxis(A, ax, 0); sh = A.shape
        A = (Fm @ A.reshape(t, -1) % q).reshape(sh); A = np.moveaxis(A, 0, ax)
    zero = (A == 0) if zero is None else (zero & (A == 0))
    del A
zero[(0,) * D] = False
print(f"zeri (due primi): {int(zero.sum())} su {t ** D - 1}", flush=True)
# forme di C125 nella famiglia: Q(c) = Σ i² cᵢ con c₀ = −Σ_{i≥1} cᵢ: coefficiente di c_i (i ≥ 1) = i² − 0 = i²
base = [(i * i) % t for i in range(1, t)]
c125 = [tuple((al * b) % t for b in base) + (0, 0, j) + (0, 0, 0, 0) for al in range(1, t) for j in range(1, t)]
sub = [v for v in zip(*np.nonzero(zero)) if all(x == 0 for x in v[4:6]) and all(x == 0 for x in v[7:])]
print(f"zeri con ν = k = 0 e senza π (controllo: a 14, 19, 24 devono essere 80): {len(sub)}; le 16 di C125: {sum(bool(zero[v]) for v in c125)}", flush=True)
nplanes = 0
for L0 in c125:
    if not zero[L0]: continue
    ok = zero.copy()
    for a in range(1, t):
        ok &= np.roll(zero, shift=tuple(-(a * x) % t for x in L0), axis=tuple(range(D)))
    for a in range(t): ok[tuple((a * x) % t for x in L0)] = False
    c = int(ok.sum()); nplanes += c
    if c:
        ex = list(zip(*np.nonzero(ok)))[:5]
        print(f"  L0={L0}: {c} forme L′ con (L0, L′) equidistribuita; esempi {ex}", flush=True)
print(f"N={N}: coppie (L0, L′) con piano: {nplanes}", flush=True)
