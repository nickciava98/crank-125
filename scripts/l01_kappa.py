# Punto 6: kappa (GKS) contro la crank di Garvan r1+2r2-2r3-r4 sui 5-nuclei di taglia = 4 (mod 5)
# e test della libreria. Due metodi: (a) identita' affine razionale dimostrata a mano, controllata sui
# rappresentanti del coset mod 5L; (b) partizioni vere (nuclei di taglia <= 59 e partizioni di 9, 14, 19, 24).
import itertools
from collections import Counter
from fractions import Fraction as Fr
from clib import *

# libreria: abaco biiettivo e formula della taglia
for n in range(16):
    for l in parts(n):
        c, q = abacus(l)
        assert unabacus(c, q) == l
for c in itertools.product(range(-3, 4), repeat=4):
    c = list(c) + [-sum(c)]
    assert sum(unabacus(c, EMPTY)) == csize(c)
print('abaco e taglia del nucleo: ok')


def rc(l):
    r = Counter((j - i) % 5 for i, x in enumerate(l) for j in range(x))
    return (r[1] + 2 * r[2] - 2 * r[3] - r[4]) % 5


# (b1) nuclei veri di taglia = 4 mod 5, taglia <= 59
cores = []
for c in itertools.product(range(-4, 5), repeat=4):
    c = list(c) + [-sum(c)]
    s = csize(c)
    if s <= 59 and s % 5 == 4:
        cores.append(c)
bad = 0
for c in cores:
    lam = unabacus(c, EMPTY)
    k = kappa_vec(c)
    g = rc(lam)
    assert g == crankG_vec(c)
    if k != (-(g + 1)) % 5:
        bad += 1
print('nuclei di taglia =4 (mod 5), <=59:', len(cores), '| kappa != -(crank_G+1):', bad)

# (a) coset mod 5L: 125 rappresentanti b.c = 4 (mod 5)
reps = 0
bad = 0
for c in itertools.product(range(5), repeat=4):
    c = list(c) + [-sum(c)]
    if sum(i * x for i, x in enumerate(c)) % 5 != 4:
        continue
    reps += 1
    if kappa_vec(c) != (-(crankG_vec(c) + 1)) % 5:
        bad += 1
print('rappresentanti del coset mod 5L:', reps, 'fallimenti:', bad)

# (b2) partizioni intere: kappa(lambda) = -(crank_G(nucleo)+1), e la crank di Garvan dipende solo dal nucleo
for n in (9, 14, 19, 24):
    ok = 0
    tot = 0
    for l in parts(n):
        c, q = abacus(l)
        tot += 1
        ok += kappa(l) == (-(rc(unabacus(c, EMPTY)) + 1)) % 5
    print('n =', n, 'partizioni', tot, 'con kappa = -(crank_G(nucleo)+1):', ok)

# beta: ordine 5, kappa sale di 1, conserva la taglia
for n in (4, 9, 14, 19):
    for l in parts(n):
        o = [l]
        for _ in range(4):
            o.append(beta(o[-1]))
        assert beta(o[-1]) == l and len(set(o)) == 5 and all(sum(x) == n for x in o)
        assert all(kappa(o[i]) == (kappa(l) + i) % 5 for i in range(5))
print('beta libero di ordine 5, kappa +1: ok')

# Lemma 1: theta biiezione nuclei di j -> nuclei di 5j+4 con crank 4
for j in range(0, 10):
    src = [c for c in (list(x) + [-sum(x)] for x in itertools.product(range(-4, 5), repeat=4)) if csize(c) == j]
    img = [th(c) for c in src]
    assert all(csize(t) == 5 * j + 4 and kappa_vec(t) == 4 for t in img)
    tgt = [c for c in (list(x) + [-sum(x)] for x in itertools.product(range(-7, 8), repeat=4)) if csize(c) == 5 * j + 4 and kappa_vec(c) == 4]
    assert sorted(map(tuple, img)) == sorted(map(tuple, tgt)) and len(set(map(tuple, img))) == len(img)
    assert all(th_inv(t) == c for c, t in zip(src, img))
print('Lemma 1 (theta) biiezione per j <= 9: ok')
