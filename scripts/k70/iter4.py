"""k70 (giro 64, riga 6): quarta coordinata su R₁ = {(κ′, collana (ν, m), π)} al livello 625, iterando dentro π il
meccanismo di C125.  π ↔ (ρ = 5-nucleo, Q₂ = 5-quoziente), Q₂ ↔ (T₂, π₂): per ogni taglia s il vettore delle
molteplicità v_s ∈ ℕ⁵ nei 5 componenti, d_s = min v_s va nella parte diagonale π₂, T₂ = {s : v_s ≠ d_s·1}.
  |T₂| ≥ 2 (F₁⁽²⁾): L′ = posizione nell'orbita della rotazione del vettore della taglia minima di T₂ (orbite libere:
             contribuiscono 0 a ogni somma con b ≠ 0, non serve calcolarle);
  |T₂| ≤ 1 (X): L′ = a_ρ·c(ρ) + j′·Q(v) + β′·L(v) + u′·ν₂ + v′·k₂ + γ·|π₂|   (mod 5)
             (v = v_s − d_s·1 il vettore dell'unica taglia ν₂ di T₂, k₂ = Σ v; se T₂ = ∅ i termini in v valgono 0).
Famiglia: (a_ρ, j′, β′, u′, v′, γ) ∈ (ℤ/5)^9.  (L, L′) equidistribuita in (ℤ/5)² ⟺ S(a, 1) = 0 per ogni a (con b = 0 è C125,
gli altri b per Galois), S(a, b) = Σ_r CN_{aL}(N − 5r)·P_{bL′}(r).  Somme modulo due primi p ≡ 1 (mod 5).
Uso: python3 iter4.py N"""
import sys, itertools, numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, abacus, parts
t = 5; N = int(sys.argv[1]); R = N // t
# --- κ′ e collana: leggi di Q(c) e Q(m) per taglia
Hc = np.zeros((N + 1, t), dtype=np.int64)
for size, c in cores_upto(t, N): Hc[size, sum(i * i * x for i, x in enumerate(c)) % t] += 1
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
Hn = np.zeros((N + 1, t), dtype=object)
for nu in range(1, N + 1):
    for k in range(1, N // nu + 1):
        if (nu * k) % t: Hn[nu * k] += neckQ[k]
# --- π: istogramma su X delle 9 coordinate di L′, per taglia r
D = 9
Hp = np.zeros((R + 1,) + (t,) * D, dtype=np.int64)
nfree = [0] * (R + 1); ntot = [0] * (R + 1)
for r in range(R + 1):
    for lam in parts(r):
        ntot[r] += 1
        c, quo = abacus(lam, t)
        sizes = set(x for q in quo for x in q)
        T2 = []; p2 = 0
        for s in sizes:
            v = [q.count(s) for q in quo]; d = min(v)
            p2 += d * s
            if any(x != d for x in v): T2.append((s, [x - d for x in v]))
        if len(T2) >= 2: nfree[r] += 1; continue
        cc = [x % t for x in c[1:]]
        if T2:
            nu2, v = T2[0]; k2 = sum(v)
            idx = cc + [sum(i * i * x for i, x in enumerate(v)) % t, sum(i * x for i, x in enumerate(v)) % t, nu2 % t, k2 % t, p2 % t]
        else:
            idx = cc + [0, 0, 0, 0, p2 % t]
        Hp[(r,) + tuple(idx)] += 1
    assert nfree[r] % t == 0, (r, nfree[r])
print(f"N={N} (n={5*N+4}): π fino a {R}; libere {sum(nfree)} su {sum(ntot)}", flush=True)
def isprime(q): return q > 1 and all(q % d for d in range(2, int(q ** .5) + 1))
primes = list(itertools.islice((q for q in range(2 ** 25, 2 ** 24, -1) if q % t == 1 and isprime(q)), 2))
base = [(al, j) for al in range(1, t) for j in range(1, t)]
results = {}
nctrl = 0
for q in primes:
    g = next(x for x in range(2, q) if pow(x, (q - 1) // t, q) != 1)
    w = pow(g, (q - 1) // t, q); wp = [pow(w, e, q) for e in range(t)]
    Fm = np.array([[wp[(i * j) % t] for j in range(t)] for i in range(t)], dtype=np.int64)
    A = Hp % q
    for ax in range(1, D + 1):
        A = np.moveaxis(A, ax, 0); sh = A.shape
        A = (Fm @ A.reshape(t, -1) % q).reshape(sh); A = np.moveaxis(A, 0, ax)
    F = A.reshape(R + 1, -1)                                      # F[r, L′] = Σ ω^{L′}
    for (al, j) in base:
        CNa = np.zeros((t, R + 1), dtype=np.int64)               # CN_{aL}(N − 5r)
        for a in range(t):
            for r in range(R + 1):
                wsz = N - t * r; acc = 0
                for s in range(wsz + 1):
                    u = wsz - s
                    if not Hn[u].any() or not Hc[s].any(): continue
                    for x in range(t):
                        if Hc[s, x] == 0: continue
                        for y in range(t):
                            if Hn[u][y]: acc += int(Hc[s, x]) * int(Hn[u][y]) * wp[(a * (al * x + j * y)) % t]
                CNa[a, r] = acc % q
        ctrl = [sum(int(CNa[a, r]) * ntot[r] for r in range(R + 1)) % q for a in range(1, t)]
        assert all(x == 0 for x in ctrl), ('C125 fallisce', al, j, q, ctrl)   # RN-003: ogni forma, ogni primo
        nctrl += 1
        S = np.zeros((t, F.shape[1]), dtype=np.int64)
        for r in range(R + 1):
            S = (S + np.outer(CNa[:, r], F[r]) % q) % q
        z = np.all(S == 0, axis=0)
        results[(al, j)] = z if (al, j) not in results else (results[(al, j)] & z)
print(f'  controllo C125 (b = 0): somme nulle per a = 1..4 per {nctrl} coppie ((α, j), primo)', flush=True)
tot = 0
for (al, j), z in results.items():
    k = int(z.sum()); tot += k
    if k: print(f"  L=({al},{j}): {k} L′; esempi {[np.unravel_index(i, (t,) * D) for i in np.nonzero(z)[0][:4]]}", flush=True)
print(f"N={N}: coppie (L, L′) equidistribuite in (ℤ/5)²: {tot}", flush=True)
