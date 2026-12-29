"""Planner for the residue (13/12/2026): a Z5 x Z5 statistic on 6-tuples of 5-cores (x_0..x_5) of total size N = 25t+24,
built from equidistributed units on clusters of size vectors sigma = (|x_0|..|x_5|).

Units (each an equidistributed Z5 statistic on its coordinates):
  C(i)      crank of x_i                       needs sigma_i = 4 (mod 5); x_i <-> (crank, gamma x_i)   [GKS (5.1)]
  CG(i)     crank of gamma x_i                 needs sigma_i = 24 (mod 25)
  B(i,j)    birank of the pair (x_i, x_j)      needs sigma_i + sigma_j = 2,3,4 (mod 5); cluster: all splits [Thm G]
  BG(i,j)   birank of (gamma x_i, x_j)         needs sigma_i = 4 (mod 5), tau_i + sigma_j = 2,3,4, tau_i = (sigma_i-4)/5;
                                               cluster: all (tau_i', sigma_j') with the same sum
A plan is two units on disjoint coordinates; its cluster is the product of the units' clusters. Decision list: a size
vector goes to the first plan (in a fixed order) whose whole cluster is applicable and not taken by earlier plans.
Within a cluster the two units are independent and equidistributed, so the pair is equidistributed in Z5^2 on the
cluster. Output: the size vectors (and weight prod a5(sigma_i)) not covered.
Usage: python3 planner.py N [N ...]"""
import itertools
import sys
from collections import Counter
from ctk import cores_upto


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for r in compositions(n - a, k - 1):
            yield (a,) + r


def units(K=6):
    U = [('C', (i,)) for i in range(K)] + [('CG', (i,)) for i in range(K)]
    U += [('B', (i, j)) for i in range(K) for j in range(i + 1, K)]
    U += [('BG', (i, j)) for i in range(K) for j in range(K) if i != j]
    return U


def coords(u):
    """Coordinates used: ('c', i) crank part of x_i, ('cg', i) crank part of gamma x_i, ('g2', i) gamma^2 x_i,
    ('x', i) the whole x_i; 'g' = gamma x_i whole = ('cg', i) + ('g2', i)."""
    k, p = u
    if k == 'C':
        return {('c', p[0])}
    if k == 'CG':
        return {('cg', p[0])}
    if k == 'B':
        return {('c', p[0]), ('cg', p[0]), ('g2', p[0]), ('c', p[1]), ('cg', p[1]), ('g2', p[1])}
    if k == 'BG':
        return {('cg', p[0]), ('g2', p[0]), ('c', p[1]), ('cg', p[1]), ('g2', p[1])}


def applicable(u, s):
    k, p = u
    if k == 'C':
        return s[p[0]] % 5 == 4
    if k == 'CG':
        return s[p[0]] % 25 == 24
    if k == 'B':
        return (s[p[0]] + s[p[1]]) % 5 in (2, 3, 4)
    if k == 'BG':
        return s[p[0]] % 5 == 4 and ((s[p[0]] - 4) // 5 + s[p[1]]) % 5 in (2, 3, 4)


def cluster_moves(u, s):
    """Size vectors reachable inside the unit's cluster from s."""
    k, p = u
    if k in ('C', 'CG'):
        return [s]
    out = []
    if k == 'B':
        i, j = p
        tot = s[i] + s[j]
        for a in range(tot + 1):
            t = list(s)
            t[i], t[j] = a, tot - a
            out.append(tuple(t))
    else:
        i, j = p
        tot = (s[i] - 4) // 5 + s[j]
        for a in range(tot + 1):
            t = list(s)
            t[i], t[j] = 5 * a + 4, tot - a
            out.append(tuple(t))
    return out


def plans(K=6):
    U = units(K)
    P = []
    for a, b in itertools.combinations(U, 2):
        if coords(a) & coords(b):
            continue
        # pair units must not move each other's fixed requirements in incompatible ways: handled by the closure test
        P.append((a, b))
    # order: small clusters first (C/CG only), then one moving unit, then two
    rank = lambda pl: sum(1 for u in pl if u[0] in ('B', 'BG'))
    P.sort(key=rank)
    return P


def rot_plans(K=6):
    """R(e): rotation of the 5 positions other than e (cyclic order by index); needs the sizes on S not all equal
    (then the rotation orbit of the size vector has 5 elements). Second unit: C(e), CG(e), or CS = crank of the unique
    core of S with size = 4 (mod 5), or CGS = crank of gamma of the unique core of S with size = 24 (mod 25)."""
    out = []
    for e in range(K):
        out += [(('R', (e,)), ('C', (e,))), (('R', (e,)), ('CG', (e,))), (('R', (e,)), ('CS', (e,))),
                (('R', (e,)), ('CGS', (e,)))]
    return out


def rot_applicable(pl, s):
    (r, (e,)), (k, _) = pl
    S = [s[i] for i in range(len(s)) if i != e]
    if len(set(S)) == 1:
        return False
    if k == 'C':
        return s[e] % 5 == 4
    if k == 'CG':
        return s[e] % 25 == 24
    if k == 'CS':
        return sum(1 for x in S if x % 5 == 4) == 1
    if k == 'CGS':
        return sum(1 for x in S if x % 25 == 24) == 1


def rot_cluster(pl, s):
    e = pl[0][1][0]
    idx = [i for i in range(len(s)) if i != e]
    out = set()
    for k in range(5):
        t = list(s)
        for a, i in enumerate(idx):
            t[i] = s[idx[(a + k) % 5]]
        out.add(tuple(t))
    return out


def cluster(pl, s):
    a, b = pl
    out = set()
    for s1 in cluster_moves(a, s):
        for s2 in cluster_moves(b, s1):
            out.add(s2)
    return out


def run(N, a5, K=6, verbose=True):
    P = plans(K)
    S = list(compositions(N, K))
    taken = {}
    for pi, pl in enumerate(P):
        for s in S:
            if s in taken:
                continue
            if not (applicable(pl[0], s) and applicable(pl[1], s)):
                continue
            cl = cluster(pl, s)
            if all(t not in taken and applicable(pl[0], t) and applicable(pl[1], t) for t in cl):
                # closure: the cluster seen from any member is the same set
                for t in cl:
                    taken[t] = pi
    left = [s for s in S if s not in taken]
    w = sum(prod(a5[x] for x in s) for s in left)
    tot = sum(prod(a5[x] for x in s) for s in S)
    if verbose:
        print('N=%d: %d size vectors, %d not covered, weight not covered %d of %d' % (N, len(S), len(left), w, tot), flush=True)
        res = Counter(tuple(sorted(x % 5 for x in s)) for s in left)
        print('   residue multisets of the uncovered:', res.most_common(8), flush=True)
    return left, taken


def prod(it):
    r = 1
    for x in it:
        r *= x
    return r


if __name__ == '__main__':
    Ns = [int(x) for x in sys.argv[1:]]
    cnt = Counter(s for s, c in cores_upto(5, max(Ns)))
    a5 = [cnt[i] for i in range(max(Ns) + 1)]
    for N in Ns:
        run(N, a5)
