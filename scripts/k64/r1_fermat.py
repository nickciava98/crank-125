"""k64 (riga 6): quarta coordinata su R1' dai quozienti di Fermat. Per 5 ∤ x, φ(x) = (x^4 − 1)/5 mod 5 (il logaritmo discreto
modulo 25 ridotto mod 5: x ↦ ω^{φ(x)} è un carattere di ordine 5 di (Z/25)*). Candidati U = a·φ(n) + b·φ(k) + e·L
(n taglia, k numero di parti della collana; 5 ∤ nk). Serve (L, U) equidistribuita in (Z/5)^2 su R1'(K) per K ≡ 23 (mod 25):
Σ ω^{xL + yU} = 0 per ogni (x, y) con y ≠ 0. Somma: [q^N] A_{xα}(q)·B_{x j, y a, y b}(q)·F(q^5), con
B(q) = Σ_{t, 5∤t} Σ_{k | t} ψ(k)·ω^{y(a φ(t/k) + b φ(k))} q^t, ψ = Σ_m ω^{x j Q(m)} sulle collane (Lemma N, esatto per enumerazione
DP qui: istogramma di Q(m) per k). Aritmetica in F_p, due primi."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
import r1_plane as R
PR = R.PRIMES
phi = lambda x: ((pow(x, 4, 125) - 1) // 5) % 5 if x % 5 else None

def run(N, alpha=1, j=1):
    cores = cores_upto(5, N)
    H0 = R.necklace_hist(N)                       # H0[k, m1, m2, m3] (Σ i m_i ≡ 0, min 0)
    # Q(m) ≡ 2 m1 + m2 + 2 m3 (mod 5) (k62: m4 ≡ m1 + 2m2 + 3m3, Q = m1 + 4m2 + 4m3 + m4)
    qh = np.zeros((N + 1, 5), dtype=object)
    for k in range(1, N + 1):
        for r in zip(*np.nonzero(H0[k] != 0)):
            qh[k, (2 * r[0] + r[1] + 2 * r[2]) % 5] += H0[k][r]
    U = N // 5
    cc = [0] * (U + 1)
    for s, _ in cores:
        if s <= U: cc[s] += 1
    F = [1] + [0] * U; sc = 1
    while sc <= U:
        new = [0] * (U + 1)
        for i, x in enumerate(F):
            if x:
                for jj in range(0, U + 1 - i, sc): new[i + jj] += x * cc[jj // sc]
        F = new; sc *= 25
    res = {}
    for (p, g) in PR:
        om = [pow(g, e, p) for e in range(5)]
        A = {}
        for x in range(5):
            a = [0] * (N + 1)
            for s, c in cores:
                Qc = sum(i * i * c[i] for i in range(5)) % 5
                a[s] = (a[s] + om[(x * alpha * Qc) % 5]) % p
            A[x] = a
        for x in range(5):
            for y in range(1, 5):
                for ab in itertools.product(range(5), repeat=2):
                    if ab == (0, 0): continue
                    Bq = [0] * (N + 1)
                    for n in range(1, N + 1):
                        for k in range(1, N // n + 1):
                            t = n * k
                            if t % 5 == 0: continue
                            psi = sum(int(qh[k, v]) * om[(x * j * v) % 5] for v in range(5)) % p
                            Bq[t] = (Bq[t] + psi * om[(y * (ab[0] * phi(n) + ab[1] * phi(k))) % 5]) % p
                    tot = 0
                    for u in range(U + 1):
                        if F[u] == 0: continue
                        rest = N - 5 * u
                        sab = sum(A[x][s] * Bq[rest - s] for s in range(rest + 1)) % p
                        tot = (tot + sab * F[u]) % p
                    res.setdefault((x, y, ab), []).append(tot)
    good = []
    for ab in itertools.product(range(5), repeat=2):
        if ab == (0, 0): continue
        if all(all(v == 0 for v in res[(x, y, ab)]) for x in range(5) for y in range(1, 5)): good.append(ab)
    nz = {ab: sum(1 for x in range(5) for y in range(1, 5) if any(res[(x, y, ab)])) for ab in itertools.product(range(5), repeat=2) if ab != (0, 0)}
    print(f"N={N} α={alpha} j={j}: (a, b) con (L, aφ(n)+bφ(k)) equidistribuita: {good}; caratteri non nulli per (a,b): {sorted(set(nz.values()))}", flush=True)
for N in map(int, sys.argv[1:]):
    for al in range(1, 5):
        for jj in range(1, 5): run(N, al, jj)
