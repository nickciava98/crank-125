"""k70: controllo indipendente di |A₀(t)(N)| per un'altra strada (giro 64).
|A₀| = (1/t)·([q^N] (q^t;q^t)^t/(q;q)^{t+1} − Σ_{t | w} a_t(N − w)·[q^w](q;q)^{−t}), con a_t dai t-nuclei enumerati
(cariche, toolkit ctk.cores_upto: altra fonte rispetto alla serie di t_counts.py) e i prodotti calcolati con sympy
in aritmetica esatta. Uso: python3 t_counts_indip.py t N…"""
import sys
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
from sympy import Poly, symbols, Rational
t = int(sys.argv[1]); Ns = [int(x) for x in sys.argv[2:]]; M = max(Ns)
q = symbols('q')
def series_inv_euler(power, M):          # (q;q)^(-power) troncata, via la ricorrenza di Euler sui pentagonali
    # coefficienti di 1/(q;q): p(n) per ricorrenza pentagonale, poi potenza per convoluzione
    p = [0] * (M + 1); p[0] = 1
    for n in range(1, M + 1):
        s, k = 0, 1
        while True:
            g1 = k * (3 * k - 1) // 2; g2 = k * (3 * k + 1) // 2
            if g1 > n: break
            sg = 1 if k % 2 else -1
            s += sg * p[n - g1]
            if g2 <= n: s += sg * p[n - g2]
            k += 1
        p[n] = s
    out = [1] + [0] * M
    for _ in range(power):
        out = [sum(out[i] * p[n - i] for i in range(n + 1)) for n in range(M + 1)]
    return out
a = [0] * (M + 1)
for size, c in cores_upto(t, M): a[size] += 1
Pinv_t = series_inv_euler(t, M)
Pinv_t1 = series_inv_euler(t + 1, M)
E = Poly(1, q)
for k in range(t, M + 1, t): E = (E * Poly(1 - q ** k, q) ** t).trunc(10 ** 60)
Ec = E.all_coeffs()[::-1] + [0] * (M + 1)
G = [sum(Ec[i] * Pinv_t1[n - i] for i in range(n + 1)) for n in range(M + 1)]
for N in Ns:
    full = G[N]
    sub = sum(a[N - w] * Pinv_t[w] for w in range(0, N + 1, t))
    assert (full - sub) % t == 0
    A0 = (full - sub) // t
    chk = sum(a[s] for s in range(N + 1))  # solo per mostrare che a è popolato
    print(f"t={t} N={N}: |A0| = {A0}  mod t = {A0 % t}")
