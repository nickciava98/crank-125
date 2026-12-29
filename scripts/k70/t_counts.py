"""k70 (giro 64, riga 6): conteggi della via di C125 al livello t³ per t primo qualunque (generalizza k67/t7_counts.py).
n = t·N + d_t con N = t·K + e_t, dove t²K + (t·e_t + d_t) è la progressione di livello t² (24n ≡ 1 mod t²).
A₀(t)(N) = {(κ′, Q)}: κ′ t-nucleo, Q t-upla di partizioni con t ∤ |Q|, rappresentante canonico: |A₀| = Σ a_t(s)·[q^w]P^t/t.
R₁(t)(N): collane di una taglia (k parti, t ∤ νk), π qualunque: Σ a_t(s)·Σ_{νk=u} neck_t(k)·p(r), s + νk + t·r = N.
Uso: python3 t_counts.py t KMAX"""
import sys
from math import comb
t, KMAX = int(sys.argv[1]), int(sys.argv[2])
c2 = next(c for c in range(t * t) if (24 * c) % (t * t) == 1)       # progressione mod t²
e, d = divmod(c2, t)                                                 # c2 = t·e + d
N = t * KMAX + e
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
Et = [0] * (N + 1); Et[0] = 1
for k in range(t, N + 1, t):
    for _ in range(t):
        for m in range(N, k - 1, -1): Et[m] -= Et[m - k]
At = mul(Et, P)
Pt = P[:]
for _ in range(t - 1): Pt = mul(Pt, P)
neck = lambda k: (comb(k + t - 1, t - 1) - (comb(k - 1, t - 1) if k >= t else 0)) // t
S1 = [0] * (N + 1)
for nu in range(1, N + 1):
    for k in range(1, N // nu + 1):
        if (nu * k) % t: S1[nu * k] += neck(k)
Pts = [0] * (N + 1)
for r in range(N // t + 1): Pts[t * r] = P[r]
R1 = mul(mul(At, S1), Pts)
Qt = [Pt[w] // t if w % t else 0 for w in range(N + 1)]
A0 = mul(At, Qt)
pfull = pv(t * t * KMAX + c2)
def v(x):
    if x == 0: return 99
    return next(k for k in range(60) if x % t ** (k + 1))
print(f"t={t}: progressione mod t² = {c2} (n = {t*t}K + {c2}), N = {t}K + {e}, n = {t}N + {d}")
for K in range(KMAX + 1):
    Nk = t * K + e; n = t * t * K + c2
    print(f"K={K:3d} n={n:5d} N={Nk:4d}  v(p(n))={v(pfull[n])}  |A0| mod t={A0[Nk] % t}  |R1| mod t={R1[Nk] % t}  v(|A0|)={v(A0[Nk])} v(|R1|)={v(R1[Nk])}  3p/t² mod t={(pfull[n] // (t*t)) % t}")
