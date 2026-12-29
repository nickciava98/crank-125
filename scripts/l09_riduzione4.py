# Punto 4: (a) l'azione H' (beta, rotazione di tutto Q, rho_in) e' libera e commuta su m' != 0, C != 0;
# (b) la forma pre(mu) fin 1 fin 1 fin Phi(lambda_J) ha le prime tre finestre libere nei tre fin (G3 le ruota).
import random
import itertools
from collections import Counter
from m125 import *
from f125 import free_windows, cut, g3_t1, g3_t2, g3_t3, W4 as W4w


def rot_Q(l):
    c, D, q = dec(l)
    return rec(c, [D[(i - 1) % 5] for i in range(5)], [q[(i - 1) % 5] for i in range(5)])


rng = random.Random(3)
res = Counter()
tested = 0
while tested < 300:
    l = rand_partition(124, rng)
    c, D, q = dec(l)
    C = sum(vsize(d) for d in D)
    if mprime(q) % 5 == 0 or C % 5 == 0:
        continue
    tested += 1
    g = (beta_c, rot_Q, rho_in)
    ok = all(f(h(l)) == h(f(l)) for f, h in itertools.combinations(g, 2))
    orb = {l}
    xs = [l]
    for f in g:
        new = []
        for x in xs:
            y = x
            for _ in range(5):
                new.append(y)
                y = f(y)
        xs = new
    res[(ok, len(set(xs)), all(sum(x) == 124 for x in xs))] += 1
print("(a) partizioni di 124 con m' != 0 e C != 0:", tested, 'esiti (commutano, orbita, taglia):', dict(res))


def pre(mu):
    cells = ''.join('A' if ch == '1' else 'BC' for ch in iota(mu))
    return ''.join({'A': '1112', 'B': '122', 'C': '212'}[x] for x in cells)


ok = 0
for s in range(300):
    j = rng.randrange(0, 15)
    mus = cores_of(j)
    if not mus:
        continue
    mu = unabacus(rng.choice(mus), EMPTY)
    M = (124 - 5 * j - 4) // 5 if (124 - 5 * j - 4) % 5 == 0 else None
    if M is None or M < 2:
        continue
    lamJ = rand_partition(5 * (M - 2), rng)
    w = pre(mu) + rng.choice(W4w) + '1' + rng.choice(W4w) + '1' + rng.choice(W4w) + iota(lamJ)
    n = sum(map(int, w))
    fw = free_windows(w, 5)
    good = n == 124 and fw[:3] == [j, j + 1, j + 2]
    # G3 (f >= 3) ruota proprio i tre fin: cambia solo le celle 5j+1..5j+14
    a0, _, c0 = cut(w, 5 * j, 5 * j + 14)
    good &= all(cut(f(w), 5 * j, 5 * j + 14)[0::2] == (a0, c0) and f(w) != w for f in (g3_t1, g3_t2, g3_t3))
    ok += good
print('(b) parole della forma ridotta con le prime tre finestre in j, j+1, j+2:', ok)
