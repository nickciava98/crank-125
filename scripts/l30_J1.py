# Punto 2, Lemma J1: estende J0 dalle mappe affini a quelle polinomiali a tratti. Controlli numerici:
# 1. il dominio (rappresentanti con kappa = 0 dei nuclei di taglia = r_t mod t) e' un laterale di un sottoreticolo di
#    rango pieno: le differenze di 400 rappresentanti casuali generano un reticolo di rango t - 1 (forma di Smith);
# 2. H = taglia + c_t vale 0 in -u e H >= 0 sui vettori casuali reali del piano somma zero;
# 3. le mosse che tolgono un uncino, M_a(n) = n + e_a - e_{a+r} (affini, inverse di quelle di l17), hanno taglia(M n) - taglia(n) + r_t lineare e
#    non nulla: l'identita' vale solo su un iperpiano, come dice J1 (nessun tratto Zariski-denso).
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '../ramo-C')
from c1_gks import GKS, abacus  # noqa: E402

random.seed(7)
for t, r in ((7, 5), (11, 6)):
    c = Fr(t * t - 1, 24)
    u = [Fr(2 * k - (t - 1), 2 * t) for k in range(t)]
    G = GKS(t, r)

    def size(n):
        return Fr(t, 2) * sum(x * x for x in n) + sum(k * x for k, x in enumerate(n))

    # 1. rappresentanti kappa = 0: alpha con somma 1 e sum i alpha_i = 0 mod t, n = nvec(alpha)
    pts = []
    while len(pts) < 400:
        a = [random.randint(-3, 3) for _ in range(t - 1)]
        a.append(1 - sum(a))
        if sum(i * x for i, x in enumerate(a)) % t == 0:
            n = G.nvec(a)
            assert size(n) % t == r % t
            pts.append(n)
    D = [[x - y for x, y in zip(p, pts[0])] for p in pts[1:]]
    # rango su Q
    M = [list(map(Fr, row)) for row in D]
    rank = 0
    for col in range(t):
        piv = next((i for i in range(rank, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(len(M)):
            if i != rank and M[i][col] != 0:
                f = M[i][col] / M[rank][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[rank])]
        rank += 1
    print('t =', t, '1. rango delle differenze dei rappresentanti kappa = 0:', rank, '(atteso', t - 1, ')')
    # 2. H in -u e positivita'
    H = lambda n: size(n) + c  # noqa: E731
    assert H([-x for x in u]) == 0
    for _ in range(2000):
        v = [Fr(random.randint(-50, 50), random.randint(1, 9)) for _ in range(t - 1)]
        v.append(-sum(v))
        assert H(v) >= 0
    print('t =', t, '2. H(-u) = 0 e H >= 0 su 2000 punti razionali del piano')
    # 3. mosse di uncino
    lin = []
    for a in range(t):
        b = (a + r) % t
        def diff(n):
            m = list(n); m[a] += 1; m[b] -= 1
            return size(m) - size(n) + r
        # coefficienti: diff e' affine in n; e' nulla ovunque?
        vals = set()
        for _ in range(50):
            v = [random.randint(-5, 5) for _ in range(t - 1)]
            v.append(-sum(v))
            vals.add(diff(v))
        lin.append(len(vals) > 1)
    print('t =', t, '3. taglia(M_a n) - taglia(n) + r_t non costante per ogni a:', all(lin))
