"""GKS 1990 (5.1) iterated (13/12/2026): theta_0..theta_4 map the 5-cores of m to the 5-cores of 5m+4 (n-vectors,
n_k = r_k - r_{k+1}); gamma is the 5-to-1 inverse. Check: every core of 5m+4 is theta_i(core of m) for exactly one
(core, i), with GKS crank 3i (mod 5); then (crank k, crank gamma k, ..., crank gamma^{a-1} k) on the 5-cores of
5^a j + 5^a - 1 is equidistributed in (Z/5)^a. Usage: python3 theta_iter.py M a"""
import sys
from collections import Counter
from ctk import cores_upto, from_abacus, rvec


def nvec(kap):
    r = rvec(kap, 5)
    return tuple(r[k] - r[(k + 1) % 5] for k in range(5))


def size_n(n):
    return (5 * sum(x * x for x in n)) // 2 + sum(i * x for i, x in enumerate(n))


def crank(n):
    """GKS Theorem 2, t = 5: 4n0 + n1 + n3 + 4n4 (mod 5)."""
    return (4 * n[0] + n[1] + n[3] + 4 * n[4]) % 5


def thetas(m):
    m0, m1, m2, m3, m4 = m
    return [
        (m1 + 2 * m2 + 2 * m4 + 1, -m1 - m2 + m3 + m4 + 1, 2 * m1 + m2 + 2 * m3, -2 * m2 - 2 * m3 - m4 - 1, -2 * m1 - m3 - 2 * m4 - 1),
        (2 * m1 + 2 * m4 + 1 + m3, -1 - m2 - 2 * m3 - 2 * m4, -2 * m1 - 2 * m2 - m4, m1 + 2 * m2 + 2 * m3, -m1 + m2 + m4 - m3),
        (m1 - m2 - m4 + m3, 2 * m2 + m4 + 1 + 2 * m3, -m1 - 2 * m4 - 1 - 2 * m3, -2 * m1 - 2 * m2 - m3, 2 * m1 + m2 + 2 * m4),
        (-2 * m1 - m2 - 2 * m4, -m1 - 2 * m2 - 2 * m3, 2 * m2 + 2 * m4 + 1 + m3, m1 + m2 - m4 - 1 - m3, 2 * m1 + 2 * m3 + m4),
        (-2 * m1 - m4 - 2 * m3, 2 * m1 + 2 * m2 + m3, m1 - m2 + m4 - m3, m2 + 2 * m4 + 1 + 2 * m3, -m1 - 2 * m2 - 2 * m4 - 1)]


if __name__ == '__main__':
    M, a = int(sys.argv[1]), int(sys.argv[2])
    top = 5 ** a * M + 5 ** a - 1
    cores = {}
    for size, c in cores_upto(5, top):
        cores.setdefault(size, set()).add(nvec(from_abacus(list(c), [()] * 5, 5)))
    bad = sum(1 for s, S in cores.items() for n in S if size_n(n) != s or sum(n) != 0)
    print('n-vector size formula and sum 0 on all cores <= %d: %d exceptions' % (top, bad))
    gamma = {}
    bad = 0
    for m in range(0, (top - 4) // 5 + 1):
        for v in cores.get(m, ()):
            for i, w in enumerate(thetas(v)):
                if sum(w) != 0 or w not in cores.get(5 * m + 4, ()) or crank(w) != (3 * i) % 5 or w in gamma:
                    bad += 1
                gamma[w] = v
        if 5 * m + 4 <= top and len(cores.get(5 * m + 4, ())) != 5 * len(cores.get(m, ())):
            bad += 1
    print('theta_i: images are cores of 5m+4 with crank 3i, injective, a5(5m+4) = 5 a5(m), m <= %d: %d exceptions'
          % ((top - 4) // 5, bad))
    for j in range(M + 1):
        N = 5 ** a * j + 5 ** a - 1
        cnt = Counter()
        for v in cores.get(N, ()):
            key, w = [], v
            for _ in range(a):
                key.append(crank(w))
                w = gamma[w]
            cnt[tuple(key)] += 1
        vals = set(cnt.values())
        print('N=%d: a5=%d, classes %d, sizes %s' % (N, len(cores.get(N, ())), len(cnt), sorted(vals)))
