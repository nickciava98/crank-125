"""Riga 7: f0, f1 (W = W0·f0(q^5) + W1·q·f1(q^5)) come prodotti ∏(1−q^n)^{c_n}: stampa c_n."""
import sys
from fractions import Fraction
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
sys.argv = [sys.argv[0], str(N)]
from dissez import run
p = [0]*(N+1); p[0] = 1
for k in range(1, N+1):
    for m in range(k, N+1): p[m] += p[m-k]
_, _, V = run(1, 1)
W = [[sum(V[M][i]*p[K-M] for M in range(K+1)) for i in range(4)] for K in range(N+1)]
def coef(K, base):  # rapporto razionale W[K]/W[base]
    x, y = W[K], W[base]
    r = None
    for a, b in zip(x, y):
        if b: r = Fraction(a, b); break
    assert all(a == r*b for a, b in zip(x, y)), K
    return r
f0 = [coef(5*m, 0) for m in range(N//5 + 1)]
f1 = [coef(5*m + 1, 1) for m in range((N - 1)//5 + 1)]
def eta_exps(f, L):
    # f = ∏_{n≥1} (1 − q^n)^{c_n}; log-derivative recursion
    f = [Fraction(x) for x in f[:L]]
    c = []
    g = f[:]          # g = f / ∏_{k<n}(1−q^k)^{c_k}
    for n in range(1, L):
        cn = -g[n]    # g = 1 − c_n q^n + ...  ⇒ c_n = −g[n]
        c.append(cn)
        # divide g by (1 − q^n)^{cn}: multiply by (1 − q^n)^{−cn}
        e = -cn
        # binomial series of (1 − q^n)^e up to L
        ser = [Fraction(0)]*L; ser[0] = Fraction(1)
        k = 1; b = Fraction(1)
        while n*k < L:
            b = b*(e - k + 1)/k
            ser[n*k] = b*(-1)**k
            k += 1
        g = [sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(L)]
    return c
print('f0 =', [str(x) for x in f0])
print('f1 =', [str(x) for x in f1])
print('c(f0) =', [str(x) for x in eta_exps(f0, len(f0))])
print('c(f1) =', [str(x) for x in eta_exps(f1, len(f1))])
