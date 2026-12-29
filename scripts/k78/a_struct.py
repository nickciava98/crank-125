"""Riga 7: struttura del fattore dei nuclei A_α(q) = Σ_c ω^{αQ(c)} q^{|κ(c)|}.
T_α = A_α · E(q) / E(q^5)^5 (= 1 per α = 0); per ogni residuo r stampa i rapporti t_r(m)/t_r(m0) se razionali
e gli esponenti c_n del prodotto, se la componente è (costante in ℤ[ω]) × (serie intera)."""
import sys, itertools
from fractions import Fraction
L = int(sys.argv[1]) if len(sys.argv) > 1 else 300
sys.argv = [sys.argv[0], '1']
from dissez import wpow, add, mul
def series_prod(exps, L):
    f = [0]*(L+1); f[0] = 1
    for n in range(1, L+1):
        e = exps(n)
        for _ in range(abs(e)):
            if e > 0:
                for m in range(L, n-1, -1): f[m] -= f[m-n]
            else:
                for m in range(n, L+1): f[m] += f[m-n]
    return f
def A(alpha):
    R = 1
    while 2.5*(R-1)**2 <= L + 50: R += 1
    S = [[0]*4 for _ in range(L+1)]
    for c in itertools.product(range(-R, R+1), repeat=4):
        cc = list(c) + [-sum(c)]
        sz = (5*sum(x*x for x in cc))//2 + sum(i*cc[i] for i in range(5))
        if 0 <= sz <= L:
            S[sz] = add(S[sz], wpow(alpha*sum(i*i*cc[i] for i in range(5)) % 5))
    return S
F = series_prod(lambda n: 1 - (5 if n % 5 == 0 else 0), L)     # E(q)/E(q^5)^5
def eta_exps(f, n0):
    f = [Fraction(x) for x in f]; c = []; g = f[:]; Lf = len(f)
    for n in range(1, Lf):
        cn = -g[n]; c.append(cn); e = -cn
        ser = [Fraction(0)]*Lf; ser[0] = Fraction(1); k = 1; b = Fraction(1)
        while n*k < Lf:
            b = b*(e - k + 1)/k; ser[n*k] = b*(-1)**k; k += 1
        g = [sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(Lf)]
    return c
for alpha in (1, 2):
    S = A(alpha)
    T = [[sum(S[a][i]*F[K-a] for a in range(K+1)) for i in range(4)] for K in range(L+1)]
    for r in range(5):
        comp = [T[5*m + r] for m in range((L - r)//5 + 1)]
        m0 = next((m for m, x in enumerate(comp) if any(x)), None)
        if m0 is None: print(f'α={alpha} r={r}: componente nulla'); continue
        base = comp[m0]; rat = []
        for x in comp:
            k = next(i for i in range(4) if base[i]); q = Fraction(x[k], base[k])
            rat.append(q if all(x[i] == q*base[i] for i in range(4)) else None)
        if None in rat: print(f'α={alpha} r={r}: non proporzionale a una sola serie; primi {comp[:4]}'); continue
        ser = rat[m0:]
        print(f'α={alpha} r={r}: q^{m0}·{base}·[{", ".join(str(x) for x in ser[:12])} …]; c_n = {[str(x) for x in eta_exps(ser, 0)[:25]]}')
