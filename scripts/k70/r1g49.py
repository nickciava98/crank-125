"""k70 (giro 64, riga 6): R₁ dentro le celle di Garvan 49 (il «prossimo passo» del giro 63), per 343.
Garvan 49 (Garvan 2001, Cor. 3.1) su P_n, n = 49K + 47: c1 dipende solo dal 7-nucleo κ; s(λ) = s(κ) + w; se s(λ) ≢ 0,
c2 = Σ i|Q_i| + g(κ) (g49_struct.py). Sulla parte A = {s(κ) + w ≢ 0, 7 ∤ w} la rotazione del quoziente è libera e
scorre c2, quindi A ∩ cella(g1, g2) ≅ {(κ, [Q]) : c1(κ) = g1} per ogni g2; pelando F₁ (≥ 2 taglie non diagonali,
orbite libere di σ₁) resta
   R₁ʳ(g1) = {(κ, collana (ν, m) con k parti, π) : c1(κ) = g1, s(κ) + w ≢ 0, w = νk + 7|π|, 7 ∤ νk, |κ| = n − 7w}.
Qui il nucleo è quello vero (taglia n − 7w, nessuna mappa γ), a differenza del modello formale R₁(7) di k67/k68.
Famiglia: s = a·c + j·Q(m) + u·ν + v·k (mod 7), a ∈ (ℤ/7)^6 sulle cariche c₁..c₆ di κ: 7⁹ − 1 forme, per ogni g1.
Uso: python3 r1g49.py n   (legge h<n>.bin, c<n>.bin scritti da ./g49cores n h<n>.bin c<n>.bin)"""
import sys, itertools, numpy as np
t = 7; n = int(sys.argv[1]); J = n // t; NB = t ** 6
H = np.fromfile(f'h{n}.bin', dtype=np.uint32).reshape(J + 1, t, NB).astype(np.int64)
C = np.fromfile(f'c{n}.bin', dtype=np.uint64).reshape(J + 1, t, t)
cnt = np.zeros((J + 1, t, t), dtype=object); cnt[0, 0, 0] = 1
for i in range(t):
    new = np.zeros_like(cnt)
    for k in range(J + 1):
        for e in range(k + 1):
            new[k] += np.roll(np.roll(cnt[k - e], (i * e) % t, axis=0), (i * i * e) % t, axis=1)
    cnt = new
neckQ = np.zeros((J + 1, t), dtype=object)
for k in range(1, J + 1):
    if k % t: neckQ[k] = cnt[k, 0] - (cnt[k - t, 0] if k >= t else 0)
NT = np.zeros((J + 1, t, t, t), dtype=object)                  # [νk][Q][ν][k]
for nu in range(1, J + 1):
    for k in range(1, J // nu + 1):
        if (nu * k) % t: NT[nu * k, :, nu % t, k % t] += neckQ[k]
p = [1] + [0] * J
for k in range(1, J + 1):
    for m in range(k, J + 1): p[m] += p[m - k]
W = np.zeros((J + 1, t, t, t), dtype=object)                   # peso w = νk + 7|π|
for w in range(J + 1):
    for r in range(w // t + 1): W[w] += NT[w - t * r] * p[r]
Wsum = [int(W[w].sum()) for w in range(J + 1)]
print(f"n={n}: nuclei {int(C.sum())}; |A ∩ R₁ʳ(g1)| per g1:", flush=True)
sizes = []
for g1 in range(t):
    tot = sum(int(H[w, g1].sum()) * Wsum[w] for w in range(1, J + 1))
    sizes.append(tot)
    print(f"  g1={g1}: |R₁ʳ| = {tot}, mod 7 = {tot % 7}", flush=True)
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
D = 9
zeroall = None
for g1 in range(t):
    zero = None
    for q in primes:
        Wq = np.array([[int(x) % q for x in W[w].ravel()] for w in range(J + 1)], dtype=np.int64)
        Jm = (H[:, g1, :].T % q) @ Wq % q                         # (7^6, 7^3), somme < 133·2^50 < 2^63
        g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
        wq = pow(g, (q - 1) // t, q)
        Fm = np.array([[pow(wq, (i * j) % t, q) for j in range(t)] for i in range(t)], dtype=np.int64)
        A = Jm.reshape((t,) * D); del Jm
        for ax in range(D):
            A = np.moveaxis(A, ax, 0); sh = A.shape
            A = (Fm @ A.reshape(t, -1) % q).reshape(sh); A = np.moveaxis(A, 0, ax)
        zero = (A == 0) if zero is None else (zero & (A == 0))
        del A
    zero[(0,) * D] = False
    good = [v for v in zip(*np.nonzero(zero)) if all(zero[tuple((u * x) % t for x in v)] for u in range(1, t))]
    print(f"  g1={g1}: zeri {int(zero.sum())}, forme equidistribuite {len(good)}; esempi {[tuple(int(x) for x in v) for v in good[:4]]}", flush=True)
    zeroall = zero if zeroall is None else (zeroall & zero)
good = [v for v in zip(*np.nonzero(zeroall)) if all(zeroall[tuple((u * x) % t for x in v)] for u in range(1, t))]
print(f"n={n}: forme equidistribuite su R₁ʳ(g1) per ogni g1 (regola uniforme): {len(good)}", flush=True)
