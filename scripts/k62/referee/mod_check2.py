"""Referee: seconda passata del controllo numerico di modularità di theta_1 = q A_1, con coefficienti esatti
(conteggi interi per classe, radice quinta in mpmath), stampa |f(tau)|, |f(gamma tau)| e la somma dei moduli dei
termini (per misurare la cancellazione), su molti d = 1 mod 5."""
import numpy as np, mpmath, sys
mpmath.mp.dps = 50
S = int(sys.argv[1])
R = int((2 * (S + 1) / 5) ** 0.5) + 2
cnt = np.zeros((S + 1, 5), dtype=np.int64)
r = np.arange(-R, R + 1)
C3, C4 = np.meshgrid(r, r, indexing='ij'); C3 = C3.ravel(); C4 = C4.ravel()
for c1 in range(-R, R + 1):
    for c2 in range(-R, R + 1):
        c0 = -(c1 + c2 + C3 + C4)
        sz = (5 * (c0 * c0 + c1 * c1 + c2 * c2 + C3 * C3 + C4 * C4)) // 2 + c1 + 2 * c2 + 3 * C3 + 4 * C4
        u = (c1 + 4 * c2 + 4 * C3 + C4) % 5
        m = sz <= S
        np.add.at(cnt, (sz[m], u[m]), 1)
w = mpmath.exp(2j * mpmath.pi / 5)
coef = [sum(int(cnt[s][u]) * w ** u for u in range(5)) for s in range(S + 1)]
def ev(tau):
    q = mpmath.exp(2j * mpmath.pi * tau); qp = q; tot = 0; ab = 0
    for c in coef:
        t = c * qp; tot += t; ab += abs(t); qp *= q
    return tot, ab
def mk(d, c=625):
    a = pow(d, -1, c); b = (a * d - 1) // c
    return (a, b, c, d)
for d in map(int, sys.argv[2:]):
    a, b, c, _ = mk(d)
    row = []
    for kk in (-1, 0, 2):
        tau = -mpmath.mpf(d) / c + mpmath.mpf(kk) / (c * 300) + 1j / mpmath.mpf(c)
        gt = (a * tau + b) / (c * tau + d)
        f1, s1 = ev(tau); f2, s2 = ev(gt)
        row.append((f2 / ((c * tau + d) ** 2 * f1), abs(f1), s1, abs(f2), s2))
    print(f"d={d} (d mod 125 = {d % 125}):", "; ".join(f"r={mpmath.nstr(x[0], 8)} |f|={mpmath.nstr(x[1], 4)} sum={mpmath.nstr(x[2], 4)} |fg|={mpmath.nstr(x[3], 4)}" for x in row), flush=True)
