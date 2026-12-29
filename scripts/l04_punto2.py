# Punto 2: le parti del mod 125 chiuse senza scelte, implementate e verificate.
# Casi: H (m' != 0 mod 5), C0 (m' = 0, C = 0, D non costante), C0const (D costante), coppie2 (m' = 0, C != 0,
# almeno due coppie buone). Per ogni campione: ricostruzione esatta, generatori di ordine 5 che commutano,
# orbita di 125 partizioni della stessa taglia, etichette che si spostano come previsto.
import itertools
import random
import sys
from collections import Counter
from multiprocessing import Pool
from m125 import *


def is_25core(l):
    m = len(l)
    B = set(l[i] + (m - 1 - i) for i in range(m))
    return all(b - 25 in B for b in B if b >= 25)


def check(arg):
    l, decomp = arg
    case = case_of(l, decomp)
    if case not in GENS:
        return case, None
    c, D, q = dec(l)
    assert rec(c, D, q) == l
    n = sum(l)
    g = GENS[case]
    for f in g:
        x = l
        for _ in range(5):
            x = f(x)
            assert sum(x) == n and case_of(x, decomp) == case
        assert x == l
    for f, h in itertools.combinations(g, 2):
        assert f(h(l)) == h(f(l))
    orb = set()
    x0 = l
    lab0 = labels(l, case)
    shifts = Counter()
    for a in range(5):
        xa = x0
        for b in range(5):
            xb = xa
            for d in range(5):
                orb.add(xb)
                xb = g[2](xb)
            xa = g[1](xa)
        x0 = g[0](x0)
    mp = mprime(q)
    for i, f in enumerate(g):
        lab1 = labels(f(l), case)
        shifts[tuple(None if u is None else (u - v) % 5 for u, v in zip(lab1, lab0))] += 1
    return case, (len(orb) == 125, tuple(sorted(shifts)), mp % 5)


def sample_uniform(seed):
    rng = random.Random(seed)
    return rand_partition(124, rng)


def sample_targeted(args):
    seed, case, n, empty_q = args
    rng = random.Random(seed)
    N = (n - 4) // 5   # j + C + 5 m' = N
    while True:
        if empty_q:
            mp = 0
        elif case == 'H':
            mp = rng.choice([x for x in range(1, N // 5 + 1) if x % 5])
        else:
            mp = rng.choice([x for x in range(0, N // 5 + 1) if x % 5 == 0])
        rest = N - 5 * mp
        if case in ('C0', 'C0const'):
            Cs = [x for x in range(0, rest + 1) if x % 5 == 0]
        else:
            Cs = list(range(0, rest + 1))
        C = rng.choice(Cs)
        j = rest - C
        if case == 'C0const':
            if C % 5 or (j - 4) % 5:
                continue
            dd = C // 5
            if not cores_of(dd) or not cores_of((j - 4) // 5):
                continue
            d = rng.choice(cores_of(dd))
            D = [d] * 5
        else:
            cut = sorted(rng.randint(0, C) for _ in range(4))
            sz = [b - a for a, b in zip([0] + cut, cut + [C])]
            if any(not cores_of(s) for s in sz):
                continue
            D = [rng.choice(cores_of(s)) for s in sz]
            if case == 'C0' and all(x == D[0] for x in D):
                continue
        if not cores_of(j):
            continue
        mu = rng.choice(cores_of(j))
        c = lemN_vec(mu, rng.randrange(5))
        # 25-quoziente di taglia mp, a caso
        cut = sorted(rng.randint(0, mp) for _ in range(24))
        sz = [b - a for a, b in zip([0] + cut, cut + [mp])]
        qq = [rand_partition(s, rng) for s in sz]
        q = [[qq[5 * i + a] for a in range(5)] for i in range(5)]
        l = rec(c, D, q)
        assert sum(l) == n
        if case_of(l, DECOMP[case]) == case:
            return l


if __name__ == '__main__':
    pool = Pool(10)
    # 1) partizioni uniformi di 124
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    U = list(map(sample_uniform, range(S)))
    print('1) partizioni uniformi di 124:', S, 'distinte', len(set(U)))
    for decomp in ('A', 'B'):
        res = pool.map(check, [(l, decomp) for l in U], chunksize=20)
        tally = Counter((case, r) for case, r in res)
        for (case, r), k in sorted(tally.items(), key=lambda t: str(t)):
            print('   decomposizione', decomp, case, k, 'esito (orbita 125, spostamenti etichette, m\' mod 5):', r)
        sys.stdout.flush()
    # 2) campioni mirati per caso, n = 124 e n = 249
    for n in (124, 249):
        for case in ('H', 'C0', 'C0const', 'coppie2'):
            L = pool.map(sample_targeted, [(1000 * n + s, case, n, False) for s in range(200)])
            res = pool.map(check, [(l, DECOMP[case]) for l in L])
            print('2) n =', n, case, 'campioni', len(L), 'distinti', len(set(L)), 'esiti', dict(Counter(r for _, r in res)))
            sys.stdout.flush()
    # 3) 25-nuclei di 124 (25-quoziente vuoto), per caso
    for case in ('C0', 'C0const', 'coppie2', 'residuo'):
        L = pool.map(sample_targeted, [(77 * s + 5, case, 124, True) for s in range(200)])
        assert all(is_25core(l) for l in L)
        res = pool.map(check, [(l, DECOMP[case]) for l in L])
        print('3) 25-nuclei di 124,', case, 'campioni', len(L), 'distinti', len(set(L)), 'esiti', dict(Counter(r for _, r in res)))
        sys.stdout.flush()
