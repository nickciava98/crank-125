"""Riga 7, identità RR (congettura, verificata numericamente): per ogni α, j ∈ (ℤ/5)*
    V_{α,j}(q) = E(q) · E(q^5)^5 · ( W0(α,j) · G(q^5) + W1(α,j) · q · H(q^5) ),
G = ∏_{n ≡ ±1 (5)} (1 − q^n)^{-1}, H = ∏_{n ≡ ±2 (5)} (1 − q^n)^{-1}, W0 = V[0], W1 = V[1] + V[0] (coefficiente di q in V/E).
Uso: rr_identity.py N α j  → controllo esatto in ℤ[ω] di tutti i coefficienti di q^0..q^N."""
import sys
N, alpha, j = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
sys.argv = [sys.argv[0], str(N)]
from dissez import run, mul, add
def series_prod(exps, L):
    """∏_{n≥1} (1 − q^n)^{exps(n)} fino a q^L, interi."""
    f = [0]*(L+1); f[0] = 1
    for n in range(1, L+1):
        e = exps(n)
        if e > 0:
            for _ in range(e):
                for m in range(L, n-1, -1): f[m] -= f[m-n]
        elif e < 0:
            for _ in range(-e):
                for m in range(n, L+1): f[m] += f[m-n]
    return f
_, _, V = run(alpha, j)
E = series_prod(lambda n: 1, N)
E5_5G5 = series_prod(lambda n: (5 if n % 5 == 0 else 0) - (1 if n % 25 in (5, 20) else 0), N)   # E(q^5)^5 G(q^5)
E5_5H5 = series_prod(lambda n: (5 if n % 5 == 0 else 0) - (1 if n % 25 in (10, 15) else 0), N)  # E(q^5)^5 H(q^5)
W0 = V[0]
W1 = add(V[1], V[0])          # V/E = V·(1 + q + …): coefficiente di q è V[1] + V[0]
bad = 0
for K in range(N+1):
    rhs = [0, 0, 0, 0]
    for m in range(K+1):
        s = E5_5G5[K-m]
        t = E5_5H5[K-m-1] if K-m-1 >= 0 else 0
        if E[m] and (s or t):
            term = [E[m]*(s*W0[i] + t*W1[i]) for i in range(4)]
            rhs = add(rhs, term)
    if rhs != V[K]: bad += 1
print(f'α={alpha} j={j} N={N}: W0={W0} W1={W1} discordanze={bad}', flush=True)
