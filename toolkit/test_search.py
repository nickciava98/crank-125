"""Row 10 validation: the blind search (run_pl.tables + subsp.zero_subspaces) finds the known cranks among its
outputs, without being told them. Run: python3 test_search.py"""
import sys
import time
from run_pl import tables
from subsp import zero_subspaces, rref_mod

FAIL = []


def check(name, ok, info=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(info) if info else ''), flush=True)
    if not ok:
        FAIL.append(name)


def same_span(U, K, R, t):
    r = lambda rows: len(rref_mod(rows, t)[0]) if rows else 0
    return r(U + R) == r(K + R) == r(U + K + R)


def found(t, k, mode, n, piece, known):
    T = tables(t, n, mode)[piece]
    R, free, dmax, bases = zero_subspaces(T, t, k)
    Rl = [tuple(x) for x in R]
    hit = [B for B, ok in bases if ok and same_span(B, known, Rl, t)]
    return len(bases), len(hit)



def main():
    t0 = time.time()
    # level 1 on cores: GKS 1990 Prop. 1 is the only line
    for t, n, gks in ((5, 124, (0, 1, 2, -2, -1)), (7, 96, (0, 2, 1, 1, -1, -1, -2))):
        nb, nh = found(t, 1, 'r', n, 0, [tuple(x % t for x in gks)])
        check('t=%d n=%d: lines on cores = {GKS}' % (t, n), nb == 1 and nh == 1, (nb, nh))
    # level 2, Garvan 2001: piece s = 0 -> (c1, c2) on the core; pieces s != 0 -> (c1, w)
    G = {5: ((0, 2, -1, 1, -2), (0, 0, 1, -1, 0)), 7: ((0, 5, -1, -1, 1, 1, -5), (0, 0, 0, 1, 4, -4, -1))}
    for t, n in ((5, 124), (5, 99), (7, 47)):
        c1, c2 = G[t]
        c1 = tuple(x % t for x in c1) + (0,)
        c2 = tuple(x % t for x in c2) + (0,)
        w = (0,) * t + (1,)
        for piece in range(t):
            known = [c1, c2] if piece == 0 else [c1, w]
            nb, nh = found(t, 2, 'rw', n, piece, known)
            check('t=%d n=%d piece %d: Garvan plane among the %d planes found' % (t, n, piece, nb), nh == 1, nh)
    print('time %.0f s, failures %d' % (time.time() - t0, len(FAIL)))
    sys.exit(1 if FAIL else 0)


if __name__ == '__main__':
    main()
