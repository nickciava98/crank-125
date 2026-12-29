# Punto 2, esplorazione: J = orbite di beta sui t-nuclei di t i + r_t  ->  t-nuclei di t i, togliendo un r_t-uncino
# che lascia l abaco a filo (la perla in cima al filo a + r_t (mod t) passa sul filo a).
# Si provano regole di scelta (rappresentante dell'orbita, filo) e si contano le collisioni.
import itertools
import sys
from collections import defaultdict
from fractions import Fraction as Fr

sys.path.insert(0, '../ramo-C')
from c1_gks import GKS  # noqa: E402

t = int(sys.argv[1]) if len(sys.argv) > 1 else 7
IMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 10
r = {7: 5, 11: 6, 5: 4}[t]
G = GKS(t, r)
b = list(range(t))


def size(n):
    return (t * sum(x * x for x in n)) // 2 + sum(i * x for i, x in enumerate(n))


def cores_by_size(maxsize):
    # enumerazione dei vettori n (somma nulla) con taglia <= maxsize
    out = defaultdict(list)
    R = 1
    while True:
        # raggio sufficiente: taglia >= (t/2)|n|^2 - (t-1)|n|_inf ... allarghiamo finche' i conteggi si stabilizzano
        cnt = 0
        res = defaultdict(list)
        for c in itertools.product(range(-R, R + 1), repeat=t - 1):
            n = list(c) + [-sum(c)]
            s = size(n)
            if s <= maxsize:
                res[s].append(tuple(n))
        tot = sum(len(v) for v in res.values())
        if R > 1 and tot == prev:
            return res
        prev = tot
        R += 1


def move(n, a):
    # perla in cima al filo s = a - r (mod t) spostata sul filo a: n_a + 1, n_s - 1; taglia cala di r se a filo
    s = (a + r) % t
    m = list(n)
    m[a] += 1
    m[s] -= 1
    return tuple(m)


def kappa_vec(n):
    a = G.alpha(list(n))
    return sum(i * x for i, x in enumerate(a)) % t


def beta_vec(n):
    a = G.alpha(list(n))
    return tuple(G.nvec([a[-1]] + a[:-1]))


if __name__ == '__main__':
    maxsize = t * IMAX + r
    C = cores_by_size(maxsize)
    for i in range(IMAX + 1):
        src = C.get(t * i + r, [])
        tgt = set(C.get(t * i, []))
        # orbite
        seen = set()
        orbits = []
        for n in src:
            if n in seen:
                continue
            o = [n]
            x = beta_vec(n)
            while x != n:
                o.append(x)
                x = beta_vec(x)
            assert len(o) == t
            seen.update(o)
            orbits.append(o)
        rules = {}
        for name in ('k0_amin', 'k0_amax', 'all_min', 'all_lexmin_img'):
            img = defaultdict(list)
            miss = 0
            for o in orbits:
                cands = []
                for c in o:
                    k = kappa_vec(c)
                    for a in range(t):
                        m = move(c, a)
                        if m in tgt:
                            cands.append((k, a, m, c))
                if name.startswith('k0'):
                    cands = [x for x in cands if x[0] == 0]
                if not cands:
                    miss += 1
                    continue
                if name == 'k0_amin':
                    ch = min(cands, key=lambda x: x[1])
                elif name == 'k0_amax':
                    ch = max(cands, key=lambda x: x[1])
                elif name == 'all_min':
                    ch = min(cands, key=lambda x: (x[1], x[0]))
                else:
                    ch = min(cands, key=lambda x: x[2])
                img[ch[2]].append(o[0])
            coll = sum(len(v) - 1 for v in img.values() if len(v) > 1)
            rules[name] = (miss, coll)
        print('i =', i, 'orbite', len(orbits), 'nuclei di t i', len(tgt), 'regole (senza mossa, collisioni):', rules)
        sys.stdout.flush()
