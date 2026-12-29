"""k67 (giro 62, riga 6): la via di C125 al livello t³ per t = 7.  Conteggi esatti (serie):
- a_7(7s + 12) = 7·a_7(s) (l'analogo di a_5(5s + 4) = 5 a_5(s), che dà la mappa γ di GKS);
- A₀(7)(K) = {(κ′, Q)}: κ′ 7-nucleo, Q 7-upla di partizioni con 7 ∤ |Q| nel rappresentante canonico (Σ i|Q_i| ≡ 0),
  |κ′| + |Q| = N = 7K + 5 (n = 49K + 47 = 7(7K+5) + 12); |A₀(7)| = Σ a_7(s)·[q^w]P^7/7;
- R₁(7)(K): collane di una taglia (k parti, 7 ∤ nk), π qualunque: Σ a_7(s)·Σ_{nk=t} neck₇(k)·p(r), s + nk + 7r = N,
  neck₇(k) = (C(k+6,6) − C(k−1,6))/7.
F₁ (≥ 2 taglie) è unione di orbite libere di ℤ/7, quindi |A₀(7)| ≡ |R₁(7)| (mod 7).  Uso: python3 t7_counts.py KMAX"""
import sys
from math import comb
KMAX = int(sys.argv[1]); N = 7 * KMAX + 5
def pv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
P = pv(N)
def mul(a, b):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i): c[i + j] += x * b[j]
    return c
E7 = [0] * (N + 1); E7[0] = 1                      # (q^7;q^7)^7 / (q;q)
for k in range(7, N + 1, 7):
    for _ in range(7):
        for m in range(N, k - 1, -1): E7[m] -= E7[m - k]
A7 = mul(E7, P)                                    # a_7
gks = all(A7[7 * s + 12] == 7 * A7[s] for s in range((N - 12) // 7 + 1))
P7 = P[:]
for _ in range(6): P7 = mul(P7, P)                 # 7-uple
neck = lambda k: (comb(k + 6, 6) - (comb(k - 1, 6) if k >= 7 else 0)) // 7
S1 = [0] * (N + 1)
for n in range(1, N + 1):
    for k in range(1, N // n + 1):
        if (n * k) % 7: S1[n * k] += neck(k)
P7s = [0] * (N + 1)
for r in range(N // 7 + 1): P7s[7 * r] = P[r]
R1 = mul(mul(A7, S1), P7s)
Q7 = [P7[w] // 7 if w % 7 else 0 for w in range(N + 1)]
A0 = mul(A7, Q7)
pfull = pv(49 * KMAX + 47)
print(f"a_7(7s+12) = 7 a_7(s) per s ≤ {(N - 12) // 7}: {gks}")
for K in range(KMAX + 1):
    Nk = 7 * K + 5; n = 49 * K + 47
    v = lambda x: next(e for e in range(40) if x % 7 ** (e + 1))
    print(f"K={K:3d} n={n:5d}  v7(p(n))={v(pfull[n])}  |A0| mod 7 = {A0[Nk] % 7}  |R1| mod 7 = {R1[Nk] % 7}  v7(|A0|)={v(A0[Nk])}  v7(|R1|)={v(R1[Nk])}")
