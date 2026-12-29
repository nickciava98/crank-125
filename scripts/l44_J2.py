# Punto 2, Lemma J2 (codici per fili a valore esatto): controlli numerici della dimostrazione.
# Dominio L0 = vettori-abaco n dei rappresentanti con kappa = 0 dei nuclei di taglia = r_t (mod t); livello
# i = (taglia - r_t)/t. In coordinate Delta (Delta_k = alpha_k - alpha_{k+1}) t i = (t/2)|Delta|^2 - t.
# 1. il piu' piccolo M con n + M(e_k - e_l) in L0 per tutti i k, l e 300 punti di L0 (lo stesso in coordinate Delta);
# 2. i rappresentanti di livello 0: in coordinate n i t termini q_k(n_k) = (t/2) n_k^2 + k n_k sommano a r_t < t, in
#    coordinate Delta i termini (t/2) Delta_k^2 sommano a t e il valore richiesto e' 0: nessun codice con t blocchi di
#    valore >= 1 puo' valere t i (ne' t i + c con c < t);
# 3. il residuo mod M di ogni punto di livello 0 si ritrova a un livello alto (n0 + M m (e_0 - e_1)).
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '../ramo-C')
from c1_gks import GKS, solve  # noqa: E402

random.seed(11)


def run(t, r):
    G = GKS(t, r)

    def alpha_of(n):
        a = solve(G.A, list(n) + [1])
        return a if all(x.denominator == 1 for x in a) else None

    def inL0(n):
        a = alpha_of(n)
        return a is not None and sum(i * x for i, x in enumerate(a)) % t == 0

    def size(n):
        return Fr(t, 2) * sum(x * x for x in n) + sum(k * x for k, x in enumerate(n))

    pts = []
    while len(pts) < 300:
        a = [random.randint(-3, 3) for _ in range(t - 1)]
        a.append(1 - sum(a))
        if sum(i * x for i, x in enumerate(a)) % t:
            continue
        pts.append(G.nvec(a))
    for M in range(1, 10 * t * t + 1):
        if all(inL0([x + M * ((j == k) - (j == l)) for j, x in enumerate(n)]) for n in pts[:60]
               for k in range(t) for l in range(t) if k != l):
            break
    ok = all(inL0([x + M * ((j == k) - (j == l)) for j, x in enumerate(n)]) for n in pts
             for k in range(t) for l in range(t) if k != l)
    print('t =', t, 'M (coordinate n) =', M, 'chiusura su 300 punti:', ok)
    # coordinate Delta: mosse t (e_k - e_l)
    okD = True
    for n in pts:
        a = alpha_of(n)
        D = [a[k] - a[(k + 1) % t] for k in range(t)]
        for k in range(t):
            for l in range(t):
                if k == l:
                    continue
                D2 = [x + t * ((j == k) - (j == l)) for j, x in enumerate(D)]
                # ricostruisci alpha da Delta e somma 1
                s = sum(sum(D2[j] for j in range(k2)) for k2 in range(t))
                a0 = Fr(1 + s, t)
                a2 = [a0 - sum(D2[j] for j in range(k2)) for k2 in range(t)]
                okD &= all(x.denominator == 1 for x in a2) and sum(i * x for i, x in enumerate(a2)) % t == 0
    print('   mosse t(e_k - e_l) in coordinate Delta restano nel dominio:', okD)
    # livello 0
    lev0 = []
    for a in __import__('itertools').product(range(-2, 3), repeat=t - 1):
        a = list(a) + [1 - sum(a)]
        if sum(i * x for i, x in enumerate(a)) % t:
            continue
        n = G.nvec(a)
        if size(n) == r:
            lev0.append((a, n))
    print('   rappresentanti di livello 0 trovati:', len(lev0))
    for a, n in lev0[:3]:
        q = [Fr(t, 2) * x * x + k * x for k, x in enumerate(n)]
        D = [a[k] - a[(k + 1) % t] for k in range(t)]
        print('   n0 =', n, 'termini q_k =', [str(x) for x in q], 'somma', sum(q), '< t =', t,
              '| Delta =', D, '(t/2)|Delta|^2 - t =', Fr(t, 2) * sum(x * x for x in D) - t)
        n2 = [x + M * 3 * ((j == 0) - (j == 1)) for j, x in enumerate(n)]
        print('   n0 + 3M(e0 - e1) in L0:', inL0(n2), 'livello', (size(n2) - r) / t)


for t, r in ((7, 5), (11, 6)):
    run(t, r)
