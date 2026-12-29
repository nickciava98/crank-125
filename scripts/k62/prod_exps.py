"""k62: esponenti e(n) di una serie f = 1 + ... come prodotto Π (1 - q^n)^{e(n)} (log-derivata)."""
import cmath
def exps(f, N):
    # f = Π (1-q^n)^{e_n}: q f'/f = -Σ_n n e_n q^n/(1-q^n) = Σ_m (-Σ_{n|m} n e_n) q^m
    L = [0]*(N+1)                        # q f'/f
    g = [0]*(N+1)                        # f'q
    for m in range(1, N+1): g[m] = m*f[m]
    # L*f = g
    for m in range(1, N+1):
        L[m] = (g[m] - sum(L[i]*f[m-i] for i in range(1, m)))/f[0]
    e = [0]*(N+1)
    for m in range(1, N+1):
        s = -L[m] - sum(n*e[n] for n in range(1, m) if m % n == 0)
        e[m] = s/m
    return e
