#!/usr/bin/env python3
"""Independent implementation of crank_125 (Theorem C125 of article.tex).

Usage:
  crank125_new.py enum N OUT.bin [--procs P]   all partitions of N, reverse lex order, 1 byte each
  crank125_new.py file N IN.txt OUT.bin        one partition per line, 1 byte each
  crank125_new.py selftest N                   Python reference vs C on all partitions of N
Byte = 25*g1 + 5*g2 + T.  Conventions: DEFINIZIONI-USATE.md.
"""
import os
import subprocess
import sys
from fractions import Fraction
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
CBIN = os.path.join(HERE, "crank125_c")

# GKS theta_i (article.tex l.223-227), coefficients of (m1,m2,m3,m4) and constant, per output coordinate
THETA = [
    [((1, 2, 0, 2), 1), ((-1, -1, 1, 1), 1), ((2, 1, 2, 0), 0), ((0, -2, -2, -1), -1), ((-2, 0, -1, -2), -1)],
    [((2, 0, 1, 2), 1), ((0, -1, -2, -2), -1), ((-2, -2, 0, -1), 0), ((1, 2, 2, 0), 0), ((-1, 1, -1, 1), 0)],
    [((1, -1, 1, -1), 0), ((0, 2, 2, 1), 1), ((-1, 0, -2, -2), -1), ((-2, -2, -1, 0), 0), ((2, 1, 0, 2), 0)],
    [((-2, -1, 0, -2), 0), ((-1, -2, -2, 0), 0), ((0, 2, 1, 2), 1), ((1, 1, -1, -1), -1), ((2, 0, 2, 1), 0)],
    [((-2, 0, -2, -1), 0), ((2, 2, 1, 0), 0), ((1, -1, -1, 1), 0), ((0, 1, 2, 2), 1), ((-1, -2, 0, -2), -1)],
]

# Proposition B / Remark rem:C125rule, f at the bottom of B, by M mod 5: coefficients of (c1..c4, d1..d4), constant
FB = {
    2: ((0, -2, -2, -1, 2, 0, 0, -2), 1),
    3: ((0, -2, 0, 2, 1, 2, 2, 0), 0),
    4: ((0, 1, 1, -2, -2, 1, 1, 0), 0),
}


def det(a):
    n = len(a)
    if n == 1:
        return a[0][0]
    return sum((-1) ** j * a[0][j] * det([row[:j] + row[j + 1:] for row in a[1:]]) for j in range(n))


def theta_inverse_data():
    data = []
    for i in range(5):
        rows = THETA[i]
        for sel in ((1, 2, 3, 4), (0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4)):
            a = [list(rows[r][0]) for r in sel]
            d = det(a)
            if d:
                break
        adj = [[(-1) ** (r + c) * det([row[:r] + row[r + 1:] for k, row in enumerate(a) if k != c]) for c in range(4)]
               for r in range(4)]
        data.append((sel, adj, d))
    return data


THINV = theta_inverse_data()


def theta_apply(i, mm):
    return [sum(c * x for c, x in zip(coef, mm)) + k for coef, k in THETA[i]]


def core_size(c):
    return (5 * sum(x * x for x in c) + 2 * sum(i * x for i, x in enumerate(c))) // 2


def gks_crank(c):
    return (4 * c[0] + c[1] + c[3] + 4 * c[4]) % 5


def gamma(c):
    """theta_i^{-1} on a 5-core of size 5m+4 given by its charge vector; i from crank = 3i."""
    i = (2 * gks_crank(c)) % 5
    sel, adj, d = THINV[i]
    rhs = [c[r] - THETA[i][r][1] for r in sel]
    mm = []
    for r in range(4):
        v = sum(adj[r][k] * rhs[k] for k in range(4))
        assert v % d == 0
        mm.append(v // d)
    assert theta_apply(i, mm) == list(c)
    return [-sum(mm)] + mm


def abacus(lam):
    """charges c_i and quotient Q_i (runner i = positions = lambda_j - j mod 5), 5*ceil(l/5) beads."""
    ell = len(lam)
    nb = 5 * ((ell + 4) // 5)
    runners = [[] for _ in range(5)]
    for j in range(1, nb + 1):
        part = lam[j - 1] if j <= ell else 0
        p = part - j + nb
        runners[p % 5].append(p // 5)
    charges = [len(runners[i]) - nb // 5 for i in range(5)]
    quot = []
    for i in range(5):
        lv = sorted(runners[i], reverse=True)
        cnt = len(lv)
        q = tuple(x for x in (lv[k] - (cnt - 1 - k) for k in range(cnt)) if x > 0)
        quot.append(q)
    return charges, quot


def count_res(length, a):
    """#{c in 1..length : c = a mod 5}"""
    a1 = (a - 1) % 5 + 1
    return 0 if length < a1 else (length - a1) // 5 + 1


def garvan25(lam):
    """Garvan 2001, Theorem 3.4 with (3.1),(3.4),(3.6),(3.7); returns (g1,g2,s)."""
    r = [0] * 5
    for j, part in enumerate(lam, start=1):
        for k in range(5):
            r[k] += count_res(part, j + k)
    c1 = 2 * r[1] - r[2] + r[3] - 2 * r[4]
    s = r[0] - sum(r[i] * r[i] - r[i] * r[(i + 1) % 5] for i in range(5))
    if s % 5 == 0:
        g2 = r[2] - r[3]
    else:
        m = len(lam)
        x = [lam[j - 1] - j for j in range(1, m + 1)]
        d = [sum(1 for v in x if v % 5 == i) for i in range(5)]
        g2 = sum(v * (v // 5) for v in x) - sum(i * (d[i] * (d[i] + 1) // 2 + d[i] * ((-m - i - 1) // 5)) for i in range(1, 5))
    return c1 % 5, g2 % 5, s, r


def mult_vectors(quot):
    sizes = {}
    for i, q in enumerate(quot):
        for part in q:
            sizes.setdefault(part, [0] * 5)[i] += 1
    return sizes


def from_mult(sizes):
    comps = []
    for i in range(5):
        parts = []
        for sz in sorted(sizes, reverse=True):
            parts += [sz] * sizes[sz][i]
        comps.append(tuple(parts))
    return tuple(comps)


def canon(quot):
    """rotate Q'_i = Q_{i+c} so that sum i|Q'_i| = 0 (needs 5 not dividing |Q|)."""
    w = sum(sum(q) for q in quot)
    b = sum(i * sum(q) for i, q in enumerate(quot)) % 5
    c = (b * pow(w, -1, 5)) % 5
    return tuple(quot[(i + c) % 5] for i in range(5))


def sigma1(quot):
    """rotate only the multiplicity vector of the smallest size of T (new_i = old_{i-1}), then canonicalize."""
    sizes = mult_vectors(quot)
    tsizes = sorted(s for s, v in sizes.items() if min(v) != max(v))
    s0 = tsizes[0]
    v = sizes[s0]
    sizes[s0] = [v[(i - 1) % 5] for i in range(5)]
    return canon(from_mult(sizes))


def qmom(x):
    return sum(i * i * x[i] for i in range(5)) % 5


def t125(kc, quot):
    sizes = mult_vectors(quot)
    tsizes = sorted(s for s, v in sizes.items() if min(v) != max(v))
    if len(tsizes) >= 2:
        orbit = [quot]
        for _ in range(4):
            orbit.append(sigma1(orbit[-1]))
        assert sigma1(orbit[-1]) == quot
        assert len(set(orbit)) == 5
        r = min(range(5), key=lambda i: orbit[i])
        return (-r) % 5
    nu = tsizes[0]
    v = sizes[nu]
    mn = min(v)
    m = [x - mn for x in v]
    assert sum(i * m[i] for i in range(5)) % 5 == 0
    return (qmom(kc) + qmom(m)) % 5


def tB(kc2, quot, M):
    if len(set(quot)) > 1:
        smin = min(quot)
        idx = [i for i in range(5) if quot[i] == smin]
        return (pow(len(idx), -1, 5) * sum(idx)) % 5
    rc, _ = abacus(quot[0])
    coef, k = FB[M % 5]
    xs = list(kc2[1:5]) + list(rc[1:5])
    return (sum(a * x for a, x in zip(coef, xs)) + k) % 5


def crank125(lam):
    n = sum(lam)
    assert n % 25 == 24
    M = (n - 24) // 25
    g1, g2, s, _ = garvan25(lam)
    kc, quot = abacus(lam)
    w = sum(sum(q) for q in quot)
    assert w == s
    if w % 5:
        k1 = gamma(kc)
        b = sum(i * sum(q) for i, q in enumerate(quot)) % 5
        c = (b * pow(w, -1, 5)) % 5
        q0 = tuple(quot[(i + c) % 5] for i in range(5))
        T = t125(k1, q0)
    else:
        k2 = gamma(gamma(kc))
        T = tB(k2, tuple(quot), M)
    return g1, g2, T


def partitions_revlex(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for a in range(min(n, maxpart), 0, -1):
        for rest in partitions_revlex(n - a, a):
            yield (a,) + rest


def ensure_c():
    src = os.path.join(HERE, "crank125_c.c")
    hdr = os.path.join(HERE, "theta_inv.h")
    if not os.path.exists(hdr) or os.path.getmtime(hdr) < os.path.getmtime(__file__):
        with open(hdr, "w") as f:
            f.write("/* generated by crank125_new.py */\n")
            for i, (sel, adj, d) in enumerate(THINV):
                f.write("static const int THSEL%d[4]={%s};\n" % (i, ",".join(map(str, sel))))
                f.write("static const long THADJ%d[4][4]={%s};\n" % (
                    i, ",".join("{" + ",".join(map(str, row)) + "}" for row in adj)))
                f.write("static const long THDET%d=%d;\n" % (i, d))
            f.write("static const int THCOEF[5][5][5]={%s};\n" % ",".join(
                "{" + ",".join("{%s,%d}" % (",".join(map(str, co)), k) for co, k in THETA[i]) + "}" for i in range(5)))
            f.write("static const int FBC[5][9]={%s};\n" % ",".join(
                "{" + ",".join(map(str, list(FB[r][0]) + [FB[r][1]])) + "}" if r in FB else "{0}" for r in range(5)))
    if not os.path.exists(CBIN) or os.path.getmtime(CBIN) < max(os.path.getmtime(src), os.path.getmtime(hdr)):
        subprocess.check_call(["cc", "-O2", "-o", CBIN, src])


def pcount_table(n):
    """P[m][a] = partitions of m with parts <= a"""
    P = [[0] * (n + 1) for _ in range(n + 1)]
    for a in range(n + 1):
        P[0][a] = 1
    for m in range(1, n + 1):
        for a in range(1, n + 1):
            P[m][a] = P[m][a - 1] + (P[m - a][a] if a <= m else 0)
    return P


def cmd_enum(n, out, procs):
    ensure_c()
    P = pcount_table(n)
    sizes = [(a, P[n - a][a]) for a in range(n, 0, -1)]
    total = sum(s for _, s in sizes)
    target = total / procs
    ranges, cur, acc = [], [], 0
    for a, s in sizes:
        cur.append(a)
        acc += s
        if acc >= target * (len(ranges) + 1) and len(ranges) < procs - 1:
            ranges.append((cur[0], cur[-1]))
            cur = []
    if cur:
        ranges.append((cur[0], cur[-1]))
    parts = []
    jobs = []
    for k, (hi, lo) in enumerate(ranges):
        pf = "%s.part%d" % (out, k)
        parts.append(pf)
        jobs.append(subprocess.Popen([CBIN, "enum", str(n), str(hi), str(lo), pf]))
    for j in jobs:
        if j.wait() != 0:
            sys.exit("C worker failed")
    with open(out, "wb") as fo:
        for pf in parts:
            with open(pf, "rb") as fi:
                while True:
                    buf = fi.read(1 << 24)
                    if not buf:
                        break
                    fo.write(buf)
            os.remove(pf)
    if os.path.getsize(out) != total:
        sys.exit("size mismatch %d != %d" % (os.path.getsize(out), total))


def cmd_file(n, inp, out):
    ensure_c()
    subprocess.check_call([CBIN, "file", str(n), inp, out])


def cmd_selftest(n):
    ensure_c()
    tmp = os.path.join(HERE, "selftest_%d.bin" % n)
    cmd_enum(n, tmp, 6)
    data = open(tmp, "rb").read()
    bad = 0
    for idx, lam in enumerate(partitions_revlex(n)):
        g1, g2, T = crank125(lam)
        if data[idx] != 25 * g1 + 5 * g2 + T:
            bad += 1
            if bad < 10:
                print("MISMATCH", lam, (g1, g2, T), data[idx])
    print("selftest n=%d: %d partitions, %d mismatches" % (n, idx + 1, bad))
    os.remove(tmp)


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    if a[0] == "enum":
        procs = 6
        if "--procs" in a:
            procs = int(a[a.index("--procs") + 1])
        cmd_enum(int(a[1]), a[2], procs)
    elif a[0] == "file":
        cmd_file(int(a[1]), a[2], a[3])
    elif a[0] == "selftest":
        cmd_selftest(int(a[1]))
    else:
        sys.exit(__doc__)
