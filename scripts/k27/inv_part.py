"""Row 11 on the partitions themselves: fibres on P_n of invariants of the 25-core gamma(lambda).

lambda <-> (gamma, 25-quotient), weight w = |25-quotient|, |gamma| = n - 25 w; #{lambda : gamma} = r25(w),
r25 = [q^w] 1/(q;q)^25.  For gamma <-> (kappa; kappa_0..kappa_4) (5-core, 5-quotient of 5-cores, s_r = |kappa_r|):
 mult5(lambda) = multiset of (s_r mod 5),  S25(lambda) = sum s_r mod 25.
Fibre(key) = sum_w r25(w) * #{25-cores of n - 25w with invariant key}.  Exact integers.
Part 2 (check): direct enumeration of all partitions of n <= NMAX (abacus), same fibres by brute force.
Usage: python3 inv_part.py n [n ...]
"""
import sys
import itertools
from math import factorial
from collections import Counter, defaultdict
from inv_fibers import a5_series
from inv_fast import mul


def r_series(t, M):
    out = [1] + [0] * M
    for _ in range(t):
        for k in range(1, M + 1):
            for i in range(k, M + 1):
                out[i] += out[i - k]
    return out


def core_fibres(N, A5):
    """fibres over 25-cores of N: dict key -> count for mult5 and S25."""
    L = N // 5
    A = [[A5[s] if s % 5 == rho else 0 for s in range(L + 1)] for rho in range(5)]
    cache = {}

    def pr(r):
        if r not in cache:
            cache[r] = A[r[0]] if len(r) == 1 else mul(pr(r[:-1]), A[r[-1]], L)
        return cache[r]
    m5 = defaultdict(int); s25 = defaultdict(int)
    for r in itertools.combinations_with_replacement(range(5), 5):
        P = pr(r)
        k = factorial(5)
        for m in Counter(r).values():
            k //= factorial(m)
        for S in range(L + 1):
            v = k * P[S] * A5[N - 5 * S]
            if v:
                m5[r] += v; s25[S % 25] += v
    return m5, s25


def fibres_P(n):
    A5 = a5_series(n)
    r25 = r_series(25, n // 25)
    F5 = defaultdict(int); F25 = defaultdict(int)
    for w in range(n // 25 + 1):
        m5, s25 = core_fibres(n - 25 * w, A5)
        for k, v in m5.items():
            F5[k] += r25[w] * v
        for k, v in s25.items():
            F25[k] += r25[w] * v
    return F5, F25


# ---------- brute force ----------
def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def beta(lam, B):
    lam = list(lam) + [0] * (B - len(lam))
    return [lam[i] + (B - 1 - i) for i in range(B)]


def from_beta(bs):
    bs = sorted(bs, reverse=True); B = len(bs)
    lam = [bs[i] - (B - 1 - i) for i in range(B)]
    return tuple(x for x in lam if x > 0)


def core_quot(lam, t):
    B = t * ((len(lam) + t - 1) // t + 1)
    bs = beta(lam, B)
    runners = [sorted(b // t for b in bs if b % t == i) for i in range(t)]
    quot = []
    core_beads = []
    for i, rn in enumerate(runners):
        quot.append(from_beta(rn))
        core_beads += [t * j + i for j in range(len(rn))]
    return from_beta(core_beads), quot


def brute(n):
    F5 = defaultdict(int); F25 = defaultdict(int)
    for lam in partitions(n):
        g, _ = core_quot(lam, 25)
        k, q = core_quot(g, 5)
        s = [sum(x) for x in q]
        assert sum(g) == sum(k) + 5 * sum(s)
        assert all(sum(core_quot(x, 5)[0]) == sum(x) for x in q)  # components are 5-cores
        F5[tuple(sorted(x % 5 for x in s))] += 1
        F25[sum(s) % 25] += 1
    return F5, F25


if __name__ == "__main__":
    args = sys.argv[1:] or ["124", "99"]
    for a in args:
        n = int(a)
        F5, F25 = fibres_P(n)
        tot = sum(F5.values())
        b5 = sorted((k, v % 125) for k, v in F5.items() if v % 125)
        b25 = sorted((k, v % 125) for k, v in F25.items() if v % 125)
        print(f"n = {n}: p(n) = {tot} ({tot % 125} mod 125); mult5 fibres {len(F5)}, not mult. of 125 {len(b5)} "
              f"e.g. {b5[:3]}; S25 fibres {len(F25)}, not mult. of 125 {len(b25)} e.g. {b25[:3]}", flush=True)
    for n in (24, 30, 36):
        B5, B25 = brute(n); F5, F25 = fibres_P(n)
        ok = dict(B5) == {k: v for k, v in F5.items() if v} and dict(B25) == {k: v for k, v in F25.items() if v}
        print(f"brute force n = {n}: {'agrees' if ok else 'DISAGREES'} ({sum(B5.values())} partitions)", flush=True)
