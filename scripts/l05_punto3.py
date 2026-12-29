# Punto 3: Teorema F125, azione libera di (Z/5)^3 su W_{125k+124} senza scelte.
import itertools
import random
import sys
from collections import Counter
from multiprocessing import Pool
from f125 import *


def check_group(w, gens, lab):
    n = sum(1 if ch == '1' else 2 for ch in w)
    l0 = lab(w)
    sh = []
    for f in gens:
        x = w
        for _ in range(5):
            x = f(x)
            assert sum(1 if ch == '1' else 2 for ch in x) == n
        assert x == w
        l1 = lab(f(w))
        sh.append(tuple((a - b) % 5 for a, b in zip(l1, l0)))
    for f, g in itertools.combinations(gens, 2):
        assert f(g(w)) == g(f(w))
    orb = set()
    xs = [w]
    for f in gens:
        new = []
        for x in xs:
            y = x
            for _ in range(5):
                new.append(y)
                y = f(y)
        xs = new
    return len(set(xs)), tuple(sh)


def count_by_windows(n, P):
    """numero di parole di W_n con f finestre libere di livello P (programmazione dinamica sui bordi)"""
    K = (n + 1) // P - 1
    dp = {(0, True, 0): 1}   # (bordo p, c'e' un bordo in P*floor(p/P), finestre libere contate)
    out = Counter()
    for p in range(n + 1):
        for (q, b, f), v in list(dp.items()):
            if q != p:
                continue
            del dp[(q, b, f)]
            if p == n:
                out[f] += v
                continue
            for s in (1, 2):
                p2 = p + s
                if p2 > n:
                    continue
                b2 = b if p2 // P == p // P else (p2 % P == 0)
                f2 = f + (1 if (p2 % P == P - 1 and b2) else 0)
                dp[(p2, b2, f2)] = dp.get((p2, b2, f2), 0) + v
    return out


def targeted_single(seed, n):
    rng = random.Random(seed)
    K = (n + 1) // 25 - 1
    i = rng.randrange(K + 1)
    fl = [rand_word(23, rng) for _ in range(K)]
    win = rand_word(24, rng)
    w = single_window_build(i, win, fl)
    assert free_windows(w, 25) == [i]
    return w


def job(arg):
    kind, seed, n = arg
    rng = random.Random(seed)
    w = rand_word(n, rng) if kind == 'uniforme' else targeted_single(seed, n)
    nf = len(free_windows(w, 25))
    size, sh = check_group(w, (f125_t1, f125_t2, f125_t3), f125_labels)
    return kind, min(nf, 3), size, sh


if __name__ == '__main__':
    # 1) F25 esaustivo su W_24
    W24 = list(map(lambda t: ''.join(t), []))
    from clib import comps
    W24 = list(comps(24))
    res = Counter(check_group(w, (f25_t1, f25_t2), f25_labels) for w in W24)
    print('1) F25 su W_24:', len(W24), 'parole; esiti (orbita, spostamenti etichette):', dict(res))
    # 2) conteggi per numero di finestre libere di livello 25
    for n in (124, 249, 374):
        cnt = count_by_windows(n, 25)
        K = (n + 1) // 25 - 1
        tot = sum(cnt.values())
        lemU2 = (K + 1) * ntil(23) ** K * ntil(24)
        print('2) n =', n, 'totale', tot, '= F(n+1):', tot == ntil(n), '| nessuna finestra:', cnt[0],
              '| una sola:', cnt[1], '= (K+1) F(24)^K F(25):', cnt[1] == lemU2, '| tutte le classi = 0 mod 125:',
              ntil(n) % 125 == 0)
        # controllo indipendente della programmazione dinamica: livello 5 contro il Lemma U del ramo D
        c5 = count_by_windows(n, 5)
        K5 = (n + 1) // 5 - 1
        print('   livello 5: una sola finestra', c5[1], '= (K+1) 3^K 5:', c5[1] == (K5 + 1) * 3 ** K5 * 5, '| nessuna:', c5[0])
    sys.stdout.flush()
    # 3) campioni a n = 124 e n = 249
    pool = Pool(10)
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    for n in (124, 249):
        jobs = [('uniforme', s, n) for s in range(S)] + [('una finestra', 10 ** 6 + s, n) for s in range(S // 4)]
        res = Counter(pool.map(job, jobs, chunksize=20))
        for k, v in sorted(res.items()):
            print('3) n =', n, k[0], 'finestre di livello 25 =', k[1] if k[1] < 3 else '>=3', 'orbita', k[2], 'spostamenti', k[3], ':', v)
        sys.stdout.flush()
    # 4) caso generale: gens(3) coincide con F125; gens(2) con F25; gens(4) libero di ordine 625 su W_624
    rng = random.Random(5)
    G3 = gens(3)
    G2 = gens(2)
    same = all(G3[0](w) == f125_t1(w) and G3[1](w) == f125_t2(w) and G3[2](w) == f125_t3(w)
               for w in [rand_word(124, rng) for _ in range(300)] + [targeted_single(s, 124) for s in range(100)])
    same2 = all(G2[0](w) == f25_t1(w) and G2[1](w) == f25_t2(w) for w in W24[::7])
    print('4) gens(3) = F125:', same, '| gens(2) = F25:', same2)
    print('   conteggio a n = 624, livello 125: una sola finestra',
          count_by_windows(624, 125)[1] == 5 * ntil(123) ** 4 * ntil(124), '| nessuna:', count_by_windows(624, 125)[0])
    G4 = gens(4)

    def job4(seed):
        return check_group(rand_word(624, random.Random(seed)), G4, lambda w: (0, 0, 0, 0))[0]
    print('   gens(4) su 40 parole uniformi di 624: orbite', Counter(map(job4, range(40))))
