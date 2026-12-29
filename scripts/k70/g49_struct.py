"""k70 (giro 64, riga 6): struttura del crank di Garvan 49 (toolkit garvan49 = Garvan 2001, Cor. 3.1) su P_n, n = 47.
Controlla: (i) c1 dipende solo dal 7-nucleo κ; (ii) s(λ) = s(κ) + w (w = peso del 7-quoziente); (iii) nel caso
s ≢ 0 (mod 7), c3(λ) − Σ_i i·|Q_i| dipende solo da κ (Q_i componenti di garvan_quotient, i = residuo del corridore).
Uso: python3 g49_struct.py n"""
import sys
sys.path.insert(0, '../../toolkit')
from ctk import parts, rvec, garvan_s, garvan49, garvan_quotient, core, garvan_c3
n = int(sys.argv[1]); t = 7
f1 = {}; f3 = {}; bad = [0, 0, 0]; tot = 0
for lam in parts(n):
    tot += 1
    k = core(lam, t); r = rvec(lam, t); rk = rvec(k, t)
    w = (n - sum(k)) // t
    g1, g2 = garvan49(lam)
    if f1.setdefault(k, g1) != g1: bad[0] += 1
    if (garvan_s(r) - garvan_s(rk) - w) % t: bad[1] += 1
    if garvan_s(r) % t:
        q = garvan_quotient(lam, t)
        assert sum(q) == w, (lam, q, w)
        v = (g2 - sum(i * x for i, x in enumerate(q))) % t
        if f3.setdefault(k, v) != v: bad[2] += 1
print(f"n={n}: {tot} partizioni, {len(f1)} nuclei; violazioni (i) {bad[0]}, (ii) {bad[1]}, (iii) {bad[2]}")
