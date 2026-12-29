"""Blind search in the shape language (row 10), 13/12/2026: statistics
    F(lam) = u_{case(lam)} . A(lam)  (mod t),  A = (lam_1, ell, omega, g),  case = [omega = 0],
with omega = number of parts 1 and g = number of parts > omega. A program is a pair (u_0, u_1) in (F_t^4)^2
(one linear form per case; depth 2: a case split and a linear form). The rank is (1, -1, 0, 0) on both cases;
the Andrews–Garvan crank is (1, 0, 0, 0) if omega = 0 and (0, 0, -1, 1) otherwise.
Equidistribution of F on P_n <=> F_0(u_0) + F_1(u_1) = 0 for the transforms of the two case laws at every
nontrivial character; meet-in-the-middle on rounded values, then exact check on every n of the list.
Usage: python3 atom_search.py t n1 n2 ..."""
import itertools
import sys
import numpy as np
from ctk import parts


def atoms(lam):
    if not lam:
        return 0, (0, 0, 0, 0)
    w = lam.count(1)
    g = sum(1 for x in lam if x > w)
    return (1 if w == 0 else 0), (lam[0], len(lam), w, g)


def laws(t, n):
    T = [np.zeros((t,) * 4, dtype=np.int64) for _ in range(2)]
    for lam in parts(n):
        c, a = atoms(lam)
        T[c][tuple(x % t for x in a)] += 1
    return T


def exact(t, n, u0, u1, cache={}):
    """Exact law from the joint table of (case, atoms mod t)."""
    if (t, n) not in cache:
        T0, T1 = laws(t, n)
        cache[(t, n)] = [(np.argwhere(T), T[T > 0]) for T in (T0, T1)]
    law = np.zeros(t, dtype=np.int64)
    for (pts, w), u in zip(cache[(t, n)], (u0, u1)):
        np.add.at(law, (pts @ np.array(u)) % t, w)
    return bool((law == law[0]).all())


if __name__ == '__main__':
    t = int(sys.argv[1])
    ns = [int(x) for x in sys.argv[2:]]
    T0, T1 = laws(t, ns[0])
    z = np.exp(-2j * np.pi / t)
    F0 = np.fft.fftn(T0.astype(float))
    F1 = np.fft.fftn(T1.astype(float))
    # F(u0,u1) at the character zeta^1 is F0[u0] + F1[u1]; the other characters j are the programs (j u0, j u1)
    key = lambda v: (round(v.real, 4), round(v.imag, 4))
    idx = {}
    for u1 in itertools.product(range(t), repeat=4):
        idx.setdefault(key(-F1[u1]), []).append(u1)
    cand = []
    for u0 in itertools.product(range(t), repeat=4):
        for u1 in idx.get(key(F0[u0]), []):
            if any(u0) or any(u1):
                cand.append((u0, u1))
    print('t=%d n=%d: float candidates %d' % (t, ns[0], len(cand)), flush=True)
    for n in ns:
        cand = [c for c in cand if exact(t, n, *c)]
        print('  exact at n=%d: %d' % (n, len(cand)), flush=True)
    # report modulo scalars
    seen = set()
    for u0, u1 in cand:
        f = next(x for x in u0 + u1 if x)
        inv = pow(f, -1, t)
        seen.add((tuple(x * inv % t for x in u0), tuple(x * inv % t for x in u1)))
    print('programs modulo scalars:', len(seen))
    for s in sorted(seen):
        print('   ', s)
