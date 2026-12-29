from functools import lru_cache
import itertools


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


@lru_cache(None)
def p(n):
    if n < 0:
        return 0
    if n == 0:
        return 1
    total = 0
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > n:
            break
        sign = 1 if k % 2 else -1
        total += sign * p(n - g1)
        if g2 <= n:
            total += sign * p(n - g2)
        k += 1
    return total


def conjugate(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0]))


def hooks(lam):
    lc = conjugate(lam)
    return [lam[i] - j - 1 + lc[j] - i - 1 + 1 for i in range(len(lam)) for j in range(lam[i])]


def is_core(lam, t):
    return all(h % t for h in hooks(lam))


def rvec(lam, t):
    r = [0] * t
    for i, row in enumerate(lam, start=1):
        for j in range(1, row + 1):
            r[(j - i) % t] += 1
    return r


def s_formula(r, t):
    return r[0] - sum(r[i] * r[i] - r[i] * r[(i + 1) % t] for i in range(t))


def abacus(lam, t, B=None):
    if B is None:
        B = t * ((len(lam) + t) // t + 1)
    beta = [(lam[i - 1] if i <= len(lam) else 0) - i + B for i in range(1, B + 1)]
    runners = [sorted([b // t for b in beta if b % t == r], reverse=True) for r in range(t)]
    quot = []
    for lev in runners:
        k = len(lev)
        q = tuple(x for x in (lev[j] - (k - 1 - j) for j in range(k)) if x > 0)
        quot.append(q)
    core_beta = sorted([r + t * m for r in range(t) for m in range(len(runners[r]))], reverse=True)
    core = tuple(x for x in (core_beta[i - 1] + i - B for i in range(1, B + 1)) if x > 0)
    return core, quot


def remove_rim_hooks_core(lam, t):
    """Core by repeated removal of border strips of length t (independent of abacus)."""
    lam = list(lam)
    while True:
        found = False
        lc = conjugate(tuple(lam))
        for i in range(len(lam)):
            for j in range(lam[i]):
                h = lam[i] - j + lc[j] - i - 1
                if h == t:
                    # remove border strip from (i, lam[i]-1) down to (lc[j]-1, j)
                    new = lam[:]
                    rows = range(i, lc[j])
                    for a in rows:
                        nxt = lam[a + 1] if a + 1 < lc[j] else j
                        new[a] = max(nxt - 1, j) if a + 1 < lc[j] else j
                    # border strip: row a keeps up to lam[a+1]-1 for a < last, last row keeps j
                    new = [x for x in new if x > 0]
                    lam = new
                    found = True
                    break
            if found:
                break
        if not found:
            return tuple(lam)


@lru_cache(None)
def tuples_count(t, s):
    """number of t-tuples of partitions of total size s"""
    if t == 0:
        return 1 if s == 0 else 0
    return sum(p(m) * tuples_count(t - 1, s - m) for m in range(s + 1))
