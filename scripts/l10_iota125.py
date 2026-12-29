# Punto 4: immersione equivariante iota125 sulle parti chiuse senza scelte (round 3, 08/12/2026).
# Principio delle etichette: iota(l) = fin(l1) 1 fin(l2) 1 fin(l3) . code(l0) . 1^pad, dove l0 e' l'elemento
# dell'orbita con etichette (0,0,0) e code e' il codice composizionale di (mu, Q_0..Q_4) di l0.
# Le prime tre finestre libere di livello 5 sono le posizioni 0, 1, 2: G3 (f >= 3) ruota i tre riempimenti.
import sys
import random
from collections import Counter
from multiprocessing import Pool
from m125 import *
from f125 import free_windows, g3_t1, g3_t2, g3_t3, W4 as W4w
from l04_punto2 import sample_targeted, sample_uniform


def normD(D):
    rots = [[D[(i - s) % 5] for i in range(5)] for s in range(5)]
    best = max(rots)
    return (-rots.index(best)) % 5


def nlabels(l, case):
    """etichette normalizzate: il k-esimo generatore sposta la k-esima di 1"""
    c, D, q = dec(l)
    if case == 'H':
        mp = mprime(q)
        inv = pow(mp, -1, 5)
        k, a, b = labels(l, case)
        return k, (a * inv) % 5, (b * inv) % 5
    if case == 'C0':
        k, a, _ = labels(l, case)
        return k, a, normD(D)
    return labels(l, case)


def pcode(p):
    if not p:
        return '22'
    return '1' * p[0] + ''.join('2' + '1' * x for x in p[1:]) + '22'


def pdecode(w, i):
    if w[i:i + 2] == '22':
        return (), i + 2
    out = []
    while True:
        k = i
        while i < len(w) and w[i] == '1':
            i += 1
        out.append(i - k)
        if w[i:i + 2] == '22':
            return tuple(out), i + 2
        assert w[i] == '2'
        i += 1


def wval(w):
    return sum(1 if ch == '1' else 2 for ch in w)


def zero_rep(l, case):
    g = GENS[case]
    lab = nlabels(l, case)
    x = l
    for f, e in zip(g, lab):
        for _ in range((-e) % 5):
            x = f(x)
    assert nlabels(x, case) == (0, 0, 0)
    return x


def code_of(l0):
    c, Q = abacus(l0)
    assert kappa_vec(c) == 0
    mu = unabacus(lemN_inv_vec(c), EMPTY)
    return pcode(mu) + ''.join(pcode(tuple(P)) for P in Q)


def iota125(l, case):
    n = sum(l)
    lab = nlabels(l, case)
    body = code_of(zero_rep(l, case))
    head = W4w[lab[0]] + '1' + W4w[lab[1]] + '1' + W4w[lab[2]]
    pad = n - wval(head) - wval(body)
    assert pad >= 0
    return head + body + '1' * pad, wval(body)


def decode(w, case):
    """inversa: dalle etichette e dal codice si ricostruisce l"""
    fill = [w[0:len(W4w[0])]]
    i = 0
    lab = []
    for k in range(3):
        for f in W4w:
            if w.startswith(f, i):
                lab.append(W4w.index(f))
                i += len(f)
                break
        if k < 2:
            assert w[i] == '1'
            i += 1
    mu, i = pdecode(w, i)
    Q = []
    for _ in range(5):
        P, i = pdecode(w, i)
        Q.append(P)
    assert set(w[i:]) <= {'1'}
    muv, _ = abacus(mu)
    c = lemN_vec(muv, 0)
    l0 = unabacus(c, Q)
    x = l0
    for f, e in zip(GENS[case], lab):
        for _ in range(e):
            x = f(x)
    return x


def check(arg):
    l, decomp = arg
    case = case_of(l, decomp)
    if case not in GENS:
        return case, None
    w, cost = iota125(l, case)
    n = sum(l)
    ok_len = wval(w) == n
    ok_win = free_windows(w, 5)[:3] == [0, 1, 2]
    ok_dec = decode(w, case) == l
    ok_eq = all(iota125(f(l), case)[0] == t(w) for f, t in zip(GENS[case], (g3_t1, g3_t2, g3_t3)))
    N = (n - 4) // 5
    return case, (ok_len, ok_win, ok_dec, ok_eq, cost <= 3 * N + 24, cost <= n - 14)


def sample_any(seed):
    rng = random.Random(seed)
    return rand_partition(249, rng)


if __name__ == '__main__':
    pool = Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    U = list(map(sample_uniform, range(1500)))
    for decomp in ('A', 'B'):
        res = pool.map(check, [(l, decomp) for l in U], chunksize=10)
        print('1) n = 124 uniformi, decomposizione', decomp, dict(Counter(res)))
        sys.stdout.flush()
    for n in (124, 249):
        for case in ('H', 'C0', 'C0const', 'coppie2'):
            L = pool.map(sample_targeted, [(1000 * n + s, case, n, False) for s in range(150)])
            res = pool.map(check, [(l, DECOMP[case]) for l in L])
            print('2) n =', n, case, 'campioni', len(L), dict(Counter(r for _, r in res)))
            sys.stdout.flush()
    for case in ('C0', 'C0const', 'coppie2'):
        L = pool.map(sample_targeted, [(77 * s + 5, case, 124, True) for s in range(150)])
        res = pool.map(check, [(l, DECOMP[case]) for l in L])
        print('3) 25-nuclei di 124,', case, dict(Counter(r for _, r in res)))
        sys.stdout.flush()
    # iniettivita' globale sui campioni: parole distinte per partizioni distinte (per decomposizione)
    for decomp in ('A', 'B'):
        seen = {}
        bad = 0
        allL = U + [l for n in (124, 249) for case in ('H', 'C0', 'C0const', 'coppie2') if DECOMP[case] == decomp
                    for l in pool.map(sample_targeted, [(1000 * n + s, case, n, False) for s in range(150)])]
        for l in set(allL):
            case = case_of(l, decomp)
            if case not in GENS:
                continue
            w = iota125(l, case)[0]
            if w in seen and seen[w] != l:
                bad += 1
            seen[w] = l
        print('4) decomposizione', decomp, 'parole', len(seen), 'collisioni', bad)
