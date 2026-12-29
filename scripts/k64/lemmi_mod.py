"""k64: due congruenze per il livello 625, con la parte modulare.
(1) Lemma C²: [q^S] C(q)² ≡ 0 (mod 25) per S ≡ 23 (mod 25). Prova: (qC)² = (η(5τ)^5/η(τ))² ∈ M_4(Γ0(5)) (carattere (·/5)² = 1),
    spazio di dimensione 3 = ⟨E4(τ), E4(5τ), Δ5⟩, Δ5 = η(τ)^4 η(5τ)^4 l'unica forma nuova (S_4(Γ0(5)) ha dimensione 1).
    Identità: (qC)² = (E4(τ) − E4(5τ))/3120 − Δ5/13 (limite di Sturm 4·6/12 = 2: si controlla fino a q^2, qui fino a 3000).
    A n = 5^a m (a ≥ 1, 5 ∤ m) σ3(n) − σ3(n/5) = 125^a σ3(m) ≡ 0 mod 125, e a(25k) = a(5)² a(k) = 25 a(k) per la forma nuova
    (a(5)² = 5^{k−2} = 25 per p ∥ N): quindi [q^{25k}](qC)² ≡ 0 (mod 25) e [q^{25k−2}] C² ≡ 0. ∎
(2) Lemma F₂: [q^N] C·S·C(q^5) ≡ 0 (mod 5) per N ≡ 14, 19, 24 (mod 25), S = Σ_{5∤t} σ*(t) q^t. Mod 5 S ≡ (qC)⊗(·/5)
    (σ*(t) ≡ σ3(t) ≡ (t/5)a5(t−1), Lemma σ3–a5). F = qC · (qC)⊗χ · q^5C(q^5) = q^6·C·S′·C(q^5) ∈ M_6(Γ0(25), (·/5)),
    esponente n = N + 6 ≡ 20, 0, 5 (mod 25). (i) n ≡ 0 (mod 25): F|U25 ∈ M_6(Γ0(25), χ), limite di Sturm 6·30/12 = 15,
    cioè a_{25j}(F) ≡ 0 per j ≤ 15 basta; (ii) n ≡ 5, 20 (mod 25): F|U5 proiettata sulle classi 1, 4 (mod 5) con i
    caratteri mod 5, in M_6(Γ0(25) ∩ Γ1(5)), indice 60, limite 30, cioè n ≤ 150. Controllo qui fino a N = 4 100."""
import numpy as np
NM = 4100
MOD = 5 ** 6
def mulm(a, b, n):
    out = np.zeros(n + 1, dtype=np.int64)
    for i in np.nonzero(a[:n + 1])[0]:
        out[i:] = (out[i:] + a[i] * b[:n + 1 - i]) % MOD
    return out
def euler(n, s):
    e = np.zeros(n + 1, dtype=np.int64); e[0] = 1
    for k in range(s, n + 1, s): e[k:] = (e[k:] - e[:n + 1 - k]) % MOD
    return e
def partitions(n):
    p = [0] * (n + 1); p[0] = 1
    pent = []; k = 1
    while k * (3 * k - 1) // 2 <= n:
        sg = 1 if k % 2 else -1
        pent += [(k * (3 * k - 1) // 2, sg), (k * (3 * k + 1) // 2, sg)]; k += 1
    pent.sort()
    for m in range(1, n + 1):
        p[m] = sum(sg * p[m - g] for g, sg in pent if g <= m) % MOD
    return np.array(p, dtype=np.int64)
P = partitions(NM); E1 = euler(NM, 1); E5 = euler(NM, 5)
C = P.copy()
for _ in range(5): C = mulm(C, E5, NM)
C2 = mulm(C, C, NM)
bad1 = [S for S in range(23, NM + 1, 25) if C2[S] % 25]
print(f"(1) [q^S]C^2 ≢ 0 mod 25 con S ≡ 23 (mod 25), S ≤ {NM}: {len(bad1)}")
s3 = np.zeros(NM + 1, dtype=np.int64)
for d in range(1, NM + 1): s3[d::d] = (s3[d::d] + d ** 3) % MOD
lhs = np.zeros(NM + 1, dtype=np.int64); lhs[2:] = C2[:NM - 1]
E4 = np.zeros(NM + 1, dtype=np.int64); E4[0] = 1; E4[1:] = 240 * s3[1:] % MOD
E45 = np.zeros(NM + 1, dtype=np.int64); E45[::5] = E4[:NM // 5 + 1]
D = np.zeros(NM + 1, dtype=np.int64); D[0] = 1
for _ in range(4): D = mulm(D, E1, NM)
for _ in range(4): D = mulm(D, E5, NM)
Delta = np.zeros(NM + 1, dtype=np.int64); Delta[1:] = D[:NM]
diff = (3120 * lhs - (E4 - E45) + 240 * Delta) % MOD
print("    3120·(qC)^2 = E4 − E4(5τ) − 240·Δ5 in Z/5^6 fino a q^%d: %s" % (NM, "OK" if not diff.any() else "NO %s" % np.nonzero(diff)[0][:5]))
a5 = int(Delta[5]); print(f"    a(5) di Δ5 = {a5 if a5 < MOD // 2 else a5 - MOD}; a(25k) = 25·a(k): {all((Delta[25*k] - 25*Delta[k]) % MOD == 0 for k in range(1, NM // 25 + 1))}")
sig = np.zeros(NM + 1, dtype=np.int64)
for k in range(1, NM + 1): sig[k::k] = (sig[k::k] + (k ** 3 + 5 * k) // 6) % MOD
S = sig.copy(); S[::5] = 0
C5 = np.zeros(NM + 1, dtype=np.int64); C5[::5] = C[:NM // 5 + 1]
X = mulm(mulm(C, S, NM), C5, NM)
bad2 = [N for N in range(NM + 1) if N % 25 in (14, 19, 24) and X[N] % 5]
print(f"(2) [q^N] C·S·C(q^5) ≢ 0 mod 5 con N ≡ 14, 19, 24 (mod 25), N ≤ {NM} (Sturm: n = N + 6 ≤ 375): {len(bad2)}")
chi = [0, 1, -1, -1, 1]
a5c = np.zeros(NM + 1, dtype=np.int64); a5c[1:] = C[:NM]                         # [q^t] qC = a5(t − 1)
tw = np.array([(chi[t % 5] * int(a5c[t])) % 5 for t in range(NM + 1)])
print("    S ≡ (qC)⊗(·/5) (mod 5) fino a", NM, ":", all((int(S[t]) - int(tw[t])) % 5 == 0 for t in range(NM + 1)))
