"""Row 9 acceptance tests: the toolkit finds again every known crank, with exact laws.
Run: python3 test_known.py   (prints one line per test, exit code 1 on failure)."""
import sys
import time
from ctk import (parts, pvec, rank, ag_crank, gks_crank, garvan25, garvan49, rvec, garvan_s, garvan_c3,
                 garvan_quotient, quotient_sizes, core, cores_upto, from_abacus, dist_enum, dyson_rank_law,
                 ag_crank_law, core_weight_law)
from collections import Counter

FAIL = []


def check(name, ok, info=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(info) if info else ''))
    if not ok:
        FAIL.append(name)


def equi(law, M):
    vals = list(law.values()) if isinstance(law, Counter) else list(law)
    return len(vals) == M and len(set(vals)) == 1


t0 = time.time()
P = pvec(400)

# 0. infrastructure
for t in (5, 7):
    cnt = Counter(s for s, c in cores_upto(t, 30))
    enum = Counter(n for n in range(31) for lam in parts(n) if core(lam, t) == lam)
    check('cores_upto t=%d sizes = enumeration, n <= 30' % t, all(cnt[n] == enum[n] for n in range(31)))
bad = sum(1 for n in range(1, 21) for lam in parts(n) for t in (5, 7)
          if garvan_quotient(lam, t) != quotient_sizes(lam, t) or sum(garvan_quotient(lam, t)) != garvan_s(rvec(lam, t)))
check('Garvan Bijection-1 sizes = abacus quotient sizes, s(lam) = total size, n <= 20', bad == 0)
check('Dyson GF = enumeration (rank mod 5, n = 24)', dyson_rank_law(24, 5) == [dist_enum(24, lambda l: rank(l) % 5)[k] for k in range(5)])
check('AG GF = enumeration (crank mod 7, n = 26)', ag_crank_law(26, 7) == [dist_enum(26, lambda l: ag_crank(l) % 7)[k] for k in range(7)])

# 1. Dyson rank: mod 5 on 5k+4, mod 7 on 7k+5 (Atkin–Swinnerton-Dyer); not mod 11 on 11k+6 (control)
check('rank mod 5, n = 5k+4 <= 399', all(equi(dyson_rank_law(n, 5), 5) for n in range(4, 400, 5)))
check('rank mod 7, n = 7k+5 <= 397', all(equi(dyson_rank_law(n, 7), 7) for n in range(5, 400, 7)))
check('control: rank not mod 11 at n = 6', not equi(dyson_rank_law(6, 11), 11))

# 2. Andrews–Garvan crank: mod 5, 7, 11
check('AG crank mod 5, n = 5k+4 <= 399', all(equi(ag_crank_law(n, 5), 5) for n in range(4, 400, 5)))
check('AG crank mod 7, n = 7k+5 <= 397', all(equi(ag_crank_law(n, 7), 7) for n in range(5, 400, 7)))
check('AG crank mod 11, n = 11k+6 <= 391', all(equi(ag_crank_law(n, 11), 11) for n in range(6, 400, 11)))
check('control: AG crank not mod 25 at n = 24', not equi(ag_crank_law(24, 25), 25))

# 3. GKS 1990 (Proposition 1): t-core cranks mod 5, 7, 11
for t, r, ns in ((5, 4, (4, 9, 14, 19)), (7, 5, (5, 12, 19)), (11, 6, (6, 17))):
    ok = all(equi(dist_enum(n, lambda l: gks_crank(l, t)), t) for n in ns)
    check('GKS crank mod %d by enumeration, n in %s' % (t, ns), ok)
for t, ns in ((5, range(4, 125, 5)), (7, range(5, 100, 7)), (11, (6, 17, 28, 39))):
    ok = all(equi(core_weight_law(n, t, lambda k, s, w: gks_crank(k, t)), t) for n in ns)
    check('GKS crank mod %d by Bijection 1 + cores, n = %s' % (t, list(ns)[-1]), ok)


# 4. Garvan 2001 Theorem 3.4 (= GKS §6): Z5 x Z5 crank on 25k+24
def g25(kap, s, w):
    r = rvec(kap, 5)
    c1 = (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5
    return (c1, (r[2] - r[3]) % 5) if s % 5 == 0 else (c1, w)


check('Garvan 25 by enumeration, n = 24, 49', all(equi(dist_enum(n, garvan25), 25) for n in (24, 49)))
check('Garvan 25 core form = definition on partitions of 24, 29',
      all(garvan25(l) == g25(core(l, 5), sum(quotient_sizes(l, 5)), sum(i * x for i, x in enumerate(quotient_sizes(l, 5))) % 5)
          for n in (24, 29) for l in parts(n)))
check('Garvan 25 by Bijection 1, n = 25k+24 <= 249', all(equi(core_weight_law(n, 5, g25), 25) for n in range(24, 250, 25)))
check('control: Garvan 25 not mod 25 at n = 19', not equi(core_weight_law(19, 5, g25), 25))


# 5. Garvan 2001 Corollary 3.1: Z7 x Z7 crank on 49k+47
def g49(kap, s, w):
    r = rvec(kap, 7)
    c1 = (5 * r[1] - r[2] - r[3] + r[4] + r[5] - 5 * r[6]) % 7
    return (c1, (r[3] + 4 * r[4] - 4 * r[5] - r[6]) % 7) if s % 7 == 0 else (c1, w)


check('Garvan 49 by enumeration, n = 47', equi(dist_enum(47, garvan49), 49))
check('Garvan 49 by Bijection 1, n = 47, 96, 145', all(equi(core_weight_law(n, 7, g49), 49) for n in (47, 96, 145)))


# 6. GKS 1990 (5.1) for 25: (crank k, crank gamma k) on the 5-cores of 25j+24, gamma = inverse of theta_0..theta_4
from theta_iter import nvec, crank as gks5, thetas


def gks25_counts(N):
    m = (N - 24) // 25
    pre = {}
    for size, c in cores_upto(5, N):
        if size in (5 * m + 4, N):
            pre.setdefault(size, []).append(nvec(from_abacus(list(c), [()] * 5, 5)))
    gamma = {}
    for v in pre.get(5 * m + 4, []):
        for w in thetas(v):
            gamma[w] = v
    return Counter((gks5(w), gks5(gamma[w])) for w in pre.get(N, []))


check('GKS 25 (crank, crank of gamma) on 5-cores of 25j+24, j <= 9',
      all(len(gks25_counts(N)) == 25 and len(set(gks25_counts(N).values())) == 1 for N in range(24, 250, 25)))


def linear25_counts(n, b=(0, 1, 1, 2, 3)):
    # Theorem M (giro 56): (gks crank, b . quotient sizes) mod 5 is a crank modulo 25 for p(25k+24)
    return Counter((gks_crank(l, 5) % 5, sum(x * y for x, y in zip(b, quotient_sizes(l, 5))) % 5) for l in parts(n))


check('linear crank mod 25 (Theorem M, b = (0,1,1,2,3)), n = 24, 49',
      all(len(linear25_counts(n)) == 25 and len(set(linear25_counts(n).values())) == 1 for n in (24, 49)))
check('linear crank mod 25 fails for b = (0,1,2,3,4), n = 24', len(set(linear25_counts(24, (0, 1, 2, 3, 4)).values())) > 1)

print('time %.1f s, failures: %d' % (time.time() - t0, len(FAIL)))
sys.exit(1 if FAIL else 0)
