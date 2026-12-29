"""Row 9: the toolkit rediscovers the known cranks by itself (blind searches, no formula given), with a PASS/FAIL per
crank. Garvan 25 and 49 planes: test_search.py. Run: python3 test_rediscover.py"""
import itertools
import sys
import time
from collections import Counter
import numpy as np
from atom_search import laws, exact
from ctk import cores_upto, from_abacus, rvec, parts
from perm_search import solve_mod, core_law
from subsp import rref_mod
from theta_iter import nvec, crank, thetas

FAIL = []


def check(name, ok, info=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(info) if info else ''), flush=True)
    if not ok:
        FAIL.append(name)


def atom_programs(t, ns):
    T0, T1 = laws(t, ns[0])
    F0, F1 = np.fft.fftn(T0.astype(float)), np.fft.fftn(T1.astype(float))
    key = lambda v: (round(v.real, 4), round(v.imag, 4))
    idx = {}
    for u1 in itertools.product(range(t), repeat=4):
        idx.setdefault(key(-F1[u1]), []).append(u1)
    cand = [(u0, u1) for u0 in itertools.product(range(t), repeat=4) for u1 in idx.get(key(F0[u0]), [])
            if any(u0) or any(u1)]
    for n in ns:
        cand = [c for c in cand if exact(t, n, *c)]
    out = set()
    for u0, u1 in cand:
        inv = pow(next(x for x in u0 + u1 if x), -1, t)
        out.add((tuple(x * inv % t for x in u0), tuple(x * inv % t for x in u1)))
    return out


def norm(p, t):
    u0, u1 = p
    inv = pow(next(x for x in u0 + u1 if x), -1, t)
    return (tuple(x * inv % t for x in u0), tuple(x * inv % t for x in u1))


t0 = time.time()
# 1. shape language, atoms (lam_1, ell, omega, g), case omega = 0: rank (5, 7) and Andrews-Garvan crank (5, 7, 11)
for t, ns in ((5, (24, 49, 74)), (7, (19, 26, 33)), (11, (17, 28, 39))):
    progs = atom_programs(t, ns)
    rank = norm(((1, t - 1, 0, 0), (1, t - 1, 0, 0)), t)
    ag = norm(((0, 0, t - 1, 1), (1, 0, 0, 0)), t)
    if t < 11:
        check('rank mod %d rediscovered (%d programs at n = %s)' % (t, len(progs), ns), rank in progs)
    else:
        check('rank not mod 11 (control)', rank not in progs)
    check('AG crank mod %d rediscovered (%d programs at n = %s)' % (t, len(progs), ns), ag in progs)
# 2. GKS 11 on 11-cores: permutation search at n0 = 6, survivors at 17, 28, 39
t = 11
X = [tuple(x % t for x in rvec(l, t)) for l in parts(6)]
Dm = [tuple((a - b) % t for a, b in zip(x, X[0])) for x in X[1:]]
cand = {tuple(u) for perm in itertools.permutations(range(2, t)) for u in [solve_mod(Dm, [1] + list(perm), t)] if u}
surv = [u for u in sorted(cand) if all(len(set(core_law(t, n, u))) == 1 for n in (17, 28, 39))]
gks11 = [x % 11 for x in (0, -6, -4, -2, -2, -1, 1, 2, 2, 4, 6)]
same = lambda u: len(rref_mod([list(u), gks11, [1] * 11], 11)[0]) == len(rref_mod([gks11, [1] * 11], 11)[0])
check('GKS 11 rediscovered: unique survivor of %d candidates' % len(cand), len(surv) == 1 and same(surv[0]))
# 3. GKS 25 on 5-cores of 25j+24: second coordinate = line in r mod 5 on each piece crank = i (depth 2, CASE o LIN);
#    the lines equidistributed on every N <= 249 are exactly the multiples of crank(gamma k) up to constants
cores = {}
for s, c in cores_upto(5, 249):
    cores.setdefault(s, []).append(from_abacus(list(c), [()] * 5, 5))
Ns = range(24, 250, 25)
ok = True
for i in range(5):
    surv = None
    data = {}
    for N in Ns:
        gam = {}
        for k in cores[(N - 4) // 5]:
            for w in thetas(nvec(k)):
                gam[w] = nvec(k)
        piece = [(tuple(x % 5 for x in rvec(k, 5)), crank(gam[nvec(k)])) for k in cores[N] if crank(nvec(k)) == i]
        data[N] = piece
        good = set()
        for u in itertools.product(range(5), repeat=5):
            c = Counter(sum(a * b for a, b in zip(u, r)) % 5 for r, _ in piece)
            if any(u) and len(c) == 5 and len(set(c.values())) == 1:
                good.add(u)
        surv = good if surv is None else surv & good
    for u in surv:
        if not any(all(len({(sum(a * b for a, b in zip(u, r)) - s * g) % 5 for r, g in data[N]}) == 1 for N in Ns)
                   for s in range(1, 5)):
            ok = False
    ok &= bool(surv)
check('GKS 25 rediscovered on 5-cores of 25j+24 <= 249: per piece, every surviving line = crank o gamma', ok)
print('time %.1f s, failures: %d' % (time.time() - t0, len(FAIL)))
sys.exit(1 if FAIL else 0)
