from fractions import Fraction

Z = 25
BL = 24
V = [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0), (0, 0, 0, 1, -1), (1, 1, 0, -1, -1)]


def fib_words(nmax):
    N = [1, 1]
    for s in range(2, nmax + 1):
        N.append(N[-1] + N[-2])
    return N


def core_quotient(lam):
    ell = len(lam)
    M = max(5, ((ell + 4) // 5) * 5)
    beads = [[] for _ in range(5)]
    for i in range(1, M + 1):
        b = (lam[i - 1] if i <= ell else 0) + M - i
        beads[b % 5].append(b // 5)
    c = [len(beads[r]) - M // 5 for r in range(5)]
    Q = []
    for r in range(5):
        bs = beads[r]
        k = len(bs)
        q = [bs[j] - (k - 1 - j) for j in range(k)]
        Q.append([x for x in q if x > 0])
    return c, Q


def alpha(c):
    g0 = c[0]
    g1 = g0 + c[1]
    g2 = g1 + c[2]
    g3 = g2 + c[3]
    assert sum(c) == 0
    S = g0 + g1 + g2 + g3
    if (S - 1) % 5 != 0:
        return None
    a = (S - 1) // 5
    al = [g0 - a, g1 - 2 * a, g2 - 2 * a, g3 - a, a]
    rec = [sum(al[i] * V[i][k] for i in range(5)) for k in range(5)]
    assert rec == list(c) and sum(al) == 1
    return al


def kappa(c):
    al = alpha(c)
    if al is None:
        raise ValueError("no integer alpha with sum 1 for %r" % (c,))
    return sum(i * al[i] for i in range(5)) % 5


def beta_map(c):
    al = alpha(c)
    ap = [al[4], al[0], al[1], al[2], al[3]]
    return tuple(sum(ap[i] * V[i][k] for i in range(5)) for k in range(5))


def theta(mu):
    m0, m1, m2, m3, m4 = mu
    return (m1 + 2 * m2 + 2 * m4 + 1, -m1 - m2 + m3 + m4 + 1, 2 * m1 + m2 + 2 * m3,
            -2 * m2 - 2 * m3 - m4 - 1, -2 * m1 - m3 - 2 * m4 - 1)


_A = [[1, 2, 0, 2], [-1, -1, 1, 1], [2, 1, 2, 0], [0, -2, -2, -1]]
_B = [-1, -1, 0, 1]


def _solve(A, b):
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(A, b)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col] / M[col][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] / M[i][i] for i in range(n)]


def L_of(c):
    cc = tuple(c)
    for _ in range(5):
        if kappa(cc) == 4:
            break
        cc = beta_map(cc)
    else:
        raise ValueError("no rotation with kappa 4")
    sol = _solve(_A, [cc[k] + _B[k] for k in range(4)])
    if any(x.denominator != 1 for x in sol):
        raise ValueError("theta^-1 not integer for %r" % (cc,))
    m1, m2, m3, m4 = [int(x) for x in sol]
    mu = (-(m1 + m2 + m3 + m4), m1, m2, m3, m4)
    assert theta(mu) == cc
    return mu


_LCACHE = {}
_STATS = {"kappaL_fail": 0}


def sigma25(lam):
    c, Q = core_quotient(lam)
    sQ = [sum(q) for q in Q]
    tq = sum(sQ)
    ct = tuple(c)
    k = kappa(ct)
    if tq % 5 != 0:
        e2 = sum(r * sQ[r] for r in range(5)) % 5
    else:
        if ct not in _LCACHE:
            mu = L_of(ct)
            _LCACHE[ct] = kappa(mu)
        e2 = _LCACHE[ct]
    return 5 * k + e2


def phi(lam):
    a = sum(1 for x in lam if x == 1)
    big = sorted(x for x in lam if x >= 2)
    return "1" * a + "".join("2" + "1" * (p - 2) for p in big)


def psi(w):
    parts = w.split("2")
    a = len(parts[0])
    tails = [len(p) for p in parts[1:]]
    return sorted([t + 2 for t in tails] + [1] * a, reverse=True)


def is_ordered(w):
    tails = [len(p) for p in w.split("2")[1:]]
    return all(tails[i] <= tails[i + 1] for i in range(len(tails) - 1))


def prefix_index(w, n):
    pos = [-1] * (n + 1)
    s = 0
    pos[0] = 0
    for i, ch in enumerate(w):
        s += 1 if ch == "1" else 2
        pos[s] = i + 1
    return pos


def free_blocks(pos, K):
    return [j for j in range(K + 1) if pos[Z * j] >= 0 and pos[Z * j + BL] >= 0]


def skeleton(w, n):
    K = (n - BL) // Z
    pos = prefix_index(w, n)
    F = free_blocks(pos, K)
    if not F:
        raise ValueError("F empty for %s" % w)
    L, R = F[0], F[-1]
    G = [L] if L == R else [L, R]
    out = []
    last = 0
    for j in G:
        out.append(w[last:pos[Z * j]])
        out.append("X")
        last = pos[Z * j + BL]
    out.append(w[last:])
    return "".join(out), len(G)


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield []
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def partitions_prefix(n, prefix):
    rem = n - sum(prefix)
    for rest in partitions(rem, prefix[-1]):
        yield prefix + rest
