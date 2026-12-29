# riga 7, giro 72: estensioni a z generico del Lemma A. Per l(c) = v(c) + 5 L(c) calcola
# f_r(z) = sum_{c: Sc=0, |k|=r mod 5} z^{l(c)} q^{|k(c)|} a q fissato e ne trova gli zeri in z.
import itertools, sys, math
import numpy as np
from mpmath import mp, mpf, polyroots, log, arg, pi
mp.dps = 60
def nuclei(K, B=10):
    out = []
    for c1, c2, c3, c4 in itertools.product(range(-B, B + 1), repeat=4):
        c0 = -(c1 + c2 + c3 + c4)
        c = (c0, c1, c2, c3, c4)
        k = (5 * sum(x * x for x in c)) // 2 + sum(i * x for i, x in enumerate(c))
        if k <= K:
            out.append((c, k))
    return out
NUC = nuclei(int(sys.argv[1]) if len(sys.argv) > 1 else 70)
def coeffs(L, r, q):
    g = {}
    for c, k in NUC:
        if k % 5 != r:
            continue
        v = c[1] + c[4] - c[2] - c[3]
        l = v + 5 * sum(a * b for a, b in zip(L, c[1:]))
        g[l] = g.get(l, mpf(0)) + mpf(q) ** k
    return g
def zeros(L, r, q, tol=mpf(10) ** -40):
    g = coeffs(L, r, q)
    big = max(abs(x) for x in g.values())
    ks = [m for m in g if abs(g[m]) > tol * big]
    lo, hi = min(ks), max(ks)
    poly = [g.get(m, mpf(0)) for m in range(hi, lo - 1, -1)]
    return polyroots(poly, maxsteps=400, extraprec=400), lo, hi
if __name__ == "__main__":
    q = mpf(sys.argv[2]) if len(sys.argv) > 2 else mpf("0.1")
    for L in [(0, 0, 0, 0)]:
        for r in range(5):
            rts, lo, hi = zeros(L, r, q)
            print("L", L, "r", r, "esponenti", lo, hi)
            for z in sorted(rts, key=lambda z: abs(z)):
                if mpf("1e-3") < abs(z) < 1e3:
                    print("   |z| %.6f  log|z|/log q %+.5f  arg/2pi %+.5f" % (abs(z), log(abs(z)) / log(q), arg(z) / (2 * pi)))
