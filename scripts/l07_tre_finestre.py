# Variante G3 del Teorema F125: tre finestre di livello 5; casi a due finestre (terne) e a una (Lemma U, due cifre).
import random
import sys
from collections import Counter
from multiprocessing import Pool
from f125 import *
from l05_punto3 import check_group, count_by_windows


def targeted(seed, n, f):
    rng = random.Random(seed)
    K = (n + 1) // 5 - 1
    tern = ['111', '12', '21']
    if f == 1:
        i = rng.randrange(K + 1)
        return single_window_build(i, rng.choice(W4), [rng.choice(tern) for _ in range(K)])
    typ = rng.choice((1, 6))
    top = K + 1 if typ == 1 else K
    trip = tuple(sorted(rng.sample(range(top + 1), 3)))
    nf = K - 1 if typ == 1 else K - 2
    return two_window_build(typ, trip, [rng.choice(tern) for _ in range(nf)], rng.choice(['11', '2']),
                            rng.choice(W4), rng.choice(W4), K)


def job(arg):
    kind, seed, n = arg
    w = rand_word(n, random.Random(seed)) if kind == 'uniforme' else targeted(seed, n, kind)
    nf = len(free_windows(w, 5))
    if nf == 2:
        assert two_window_build(*two_window_parts(w)) == w
    size, sh = check_group(w, (g3_t1, g3_t2, g3_t3), g3_labels)
    return str(kind), min(nf, 3), size, sh


if __name__ == '__main__':
    pool = Pool(10)
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    for n in (124, 249):
        jobs = [('uniforme', s, n) for s in range(S)] + [(1, 10 ** 6 + s, n) for s in range(S)] + [(2, 2 * 10 ** 6 + s, n) for s in range(S)]
        res = Counter(pool.map(job, jobs, chunksize=20))
        for k, v in sorted(res.items()):
            print('n =', n, 'campione', k[0], 'finestre', k[1] if k[1] < 3 else '>=3', 'orbita', k[2], 'spostamenti', k[3], ':', v)
        sys.stdout.flush()
    # le terne parametrizzano tutte le parole a due finestre: conteggio
    for n in (24, 49, 124):
        K = (n + 1) // 5 - 1
        from math import comb
        print('n =', n, 'parole a due finestre = 25*(3^(K-1) C(K+2,3) + 2*3^(K-2) C(K+1,3)):',
              count_by_windows(n, 5)[2] == 25 * (3 ** (K - 1) * comb(K + 2, 3) + 2 * 3 ** (K - 2) * comb(K + 1, 3)))
