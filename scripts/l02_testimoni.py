# Teorema O, passo 3: testimoni dei punti fissi per le 12 classi "una sola coppia buona".
# a5(s) = numero di 5-nuclei di taglia s (dal reticolo, taglia = 5/2|c|^2 + b.c), B(s) = coppie di nuclei di taglia
# totale s. Secondo metodo per a5: conteggio delle partizioni senza 5-uncini (s <= 30).
import itertools
from collections import Counter
from clib import *

NMAX = 499
a5 = Counter()
R = 16
for c in itertools.product(range(-R, R + 1), repeat=4):
    c = list(c) + [-sum(c)]
    s = csize(c)
    if s <= NMAX:
        a5[int(s)] += 1
a5 = [a5[s] for s in range(NMAX + 1)]
# controllo del raggio: con R = 19 i conteggi fino a NMAX non cambiano
chk = Counter()
for c in itertools.product(range(-19, 20), repeat=4):
    c = list(c) + [-sum(c)]
    s = csize(c)
    if s <= NMAX:
        chk[int(s)] += 1
assert all(chk[s] == a5[s] for s in range(NMAX + 1))


def is_core(l):
    return abacus(l)[1] == EMPTY


assert all(a5[s] == sum(1 for l in parts(s) if is_core(l)) for s in range(31))
print('a5(0..14) =', a5[:15], '(controllato con le partizioni per s <= 30)')
B = [sum(a5[i] * a5[s - i] for i in range(s + 1)) for s in range(NMAX + 1)]

classes = []
for good in range(3):
    for bad in itertools.product((0, 1), repeat=2):
        p = [None] * 3
        bi = [k for k in range(3) if k != good]
        p[bi[0]], p[bi[1]] = bad
        p[good] = (4 - sum(bad)) % 5
        classes.append(tuple(p))
assert len(classes) == 12 and all(sum(x) % 5 == 4 and sum(1 for y in x if y >= 2) == 1 for x in classes)


def witness_ii(p, N):
    good = next(k for k in range(3) if p[k] >= 2)
    bi = [k for k in range(3) if k != good]
    for s1 in range(p[bi[0]], N + 1, 5):
        for s2 in range(p[bi[1]], N + 1 - s1, 5):
            s = N - s1 - s2
            if B[s1] % 5 and B[s2] % 5 and B[s] % 25:
                return (s1, s2, s, B[s] % 25)
    return None


print('(ii) dominio a somme di coppia fissate, N = 24:')
for p in classes:
    print('  classe', p, 'testimone (s_cattiva1, s_cattiva2, s_buona, B(s_buona) mod 25):', witness_ii(p, 24))
okN = all(witness_ii(p, N) for p in classes for N in range(24, NMAX + 1, 25))
print('(ii) testimone per tutte le 12 classi e tutti gli N = 24 (mod 25) fino a', NMAX, ':', okN)


def witness_i(p, N):
    # residui (mu,d0),(d1,d2),(d3,d4) con somme di coppia p, nessun residuo 4, taglie s_i = r_i con a5(s_i) != 0 mod 5
    for rs in itertools.product(range(4), repeat=6):
        if tuple((rs[2 * k] + rs[2 * k + 1]) % 5 for k in range(3)) != p:
            continue
        # cerca taglie con somma N
        opts = [[s for s in range(r, N + 1, 5) if a5[s] % 5] for r in rs]
        for combo in itertools.product(*[o[:4] for o in opts]):
            if sum(combo) == N:
                return rs, combo
    return None


print('(i)/(iii) nuclei singoli, N = 24:')
for p in classes:
    w = witness_i(p, 24)
    print('  classe', p, 'residui', w[0], 'taglie', w[1], 'a5:', [a5[s] for s in w[1]])
print('a5(5j+4) = 0 mod 5 per 5j+4 <= 499:', all(a5[s] % 5 == 0 for s in range(4, NMAX + 1, 5)))
okN = all(witness_i(p, N) for p in classes for N in range(24, 150, 25))
print('(i) testimone per tutte le 12 classi e N = 24, 49, ..., 124:', okN)
