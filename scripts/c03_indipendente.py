import os
import hashlib
import sys
import time
from itertools import product
from multiprocessing import Pool

import numpy as np

FILLS = ["1111", "112", "121", "211", "22"]
FIDX = {f: i for i, f in enumerate(FILLS)}
NONE = 255

N = 0
K = 0
COMP = None
FUSE_FIRST = {}
FUSE_SECOND = set()
S_ARR = None


def ncomp(m):
    a, b = 1, 1
    for _ in range(m):
        a, b = b, a + b
    return a


def setup(n):
    global N, K, COMP, FUSE_FIRST, FUSE_SECOND
    N = n
    K = (n - 4) // 5
    COMP = [ncomp(m) for m in range(n + 1)]
    FUSE_FIRST = {}
    FUSE_SECOND = set()
    if K == 1:
        pairs = [("11112111", "2121111")]
    else:
        pairs = []
        for p, l in (("", 0), ("1112", 1), ("122", 1)):
            pairs.append((p + "1111" + "2111" * (K - l), p + "1111" + "221" + "2111" * (K - l - 1)))
    for a, b in pairs:
        assert sum(map(int, a)) == n and sum(map(int, b)) == n, (a, b)
        ga, ra = rep_of(a)
        gb, rb = rep_of(b)
        assert len(ga) == 1 and len(gb) == 1, ("fusion of non single-block cell", a, b)
        assert ra != rb
        assert ra not in FUSE_FIRST and rb not in FUSE_SECOND
        FUSE_FIRST[ra] = rb
        FUSE_SECOND.add(rb)


def positions(w):
    pos = [-1] * (N + 1)
    p = 0
    pos[0] = 0
    for i, ch in enumerate(w):
        p += 1 if ch == "1" else 2
        pos[p] = i + 1
    return pos


def g_of(w, pos=None):
    if pos is None:
        pos = positions(w)
    free = [j for j in range(K + 1) if pos[5 * j] >= 0 and pos[5 * j + 4] >= 0]
    assert free
    return (free[0],) if free[0] == free[-1] else (free[0], free[-1]), pos


def fill(w, pos, j):
    return w[pos[5 * j]:pos[5 * j + 4]]


def rebuild(w, pos, g, key):
    out = []
    last = 0
    for j, f in zip(g, key):
        out.append(w[last:pos[5 * j]])
        out.append(FILLS[f])
        last = pos[5 * j + 4]
    out.append(w[last:])
    return "".join(out)


def rep_of(w):
    g, pos = g_of(w)
    return g, rebuild(w, pos, g, (0,) * len(g))


def sorted_rank(w):
    parts = w.split("2")
    a = len(parts[0])
    tails = [len(x) for x in parts[1:]]
    r = len(tails)
    for i in range(r - 1):
        if tails[i] > tails[i + 1]:
            return False, None
    big = tails[-1] + 2 if r else 1
    return True, (big - (a + r)) % 5


def lex_rank(w):
    rk = 0
    p = 0
    for ch in w:
        if ch == "2":
            rk += COMP[N - p - 1]
            p += 2
        else:
            p += 1
    return rk


def cell_members(w, pos, g):
    return [(key, rebuild(w, pos, g, key)) for key in product(range(5), repeat=len(g))]


def completions(prefix, psum):
    out = []

    def rec(cur, s):
        if s == N:
            out.append(cur)
            return
        rec(cur + "1", s + 1)
        if s + 2 <= N:
            rec(cur + "2", s + 2)

    rec(prefix, psum)
    return out


def pass1(task):
    prefix, psum = task
    ranks = []
    svals = []
    cover = []
    stats = {"cells1": 0, "cells2": 0, "fused": 0, "invalid": 0, "gmismatch": 0, "sizebad": 0}
    for w in completions(prefix, psum):
        g, pos = g_of(w)
        if any(fill(w, pos, j) != "1111" for j in g):
            continue
        if w in FUSE_SECOND:
            continue
        members = cell_members(w, pos, g)
        m = 5 ** (len(g) - 1)
        if w in FUSE_FIRST:
            w2 = FUSE_FIRST[w]
            g2, pos2 = g_of(w2)
            members = [((0,) + key, y) for key, y in members] + [((1,) + key, y) for key, y in cell_members(w2, pos2, g2)]
            m = 2
            stats["fused"] += 1
            gref = None
        else:
            stats["cells1" if len(g) == 1 else "cells2"] += 1
            gref = g
        if len(set(y for _, y in members)) != 5 * m:
            stats["sizebad"] += 1
        counts = [0] * 5
        unordered = []
        for key, y in members:
            gy, _ = g_of(y)
            if gref is not None and gy != gref:
                stats["gmismatch"] += 1
            cover.append(lex_rank(y))
            ok, rk = sorted_rank(y)
            if ok:
                counts[rk] += 1
            else:
                unordered.append((key, y))
        if any(c > m for c in counts):
            stats["invalid"] += 1
        comp = []
        for v in range(5):
            comp.extend([v] * max(0, m - counts[v]))
        unordered.sort()
        if len(comp) != len(unordered):
            stats["sizebad"] += 1
        for (key, y), v in zip(unordered, comp):
            ranks.append(lex_rank(y))
            svals.append(v)
    return (np.array(ranks, dtype=np.int64), np.array(svals, dtype=np.uint8),
            np.array(cover, dtype=np.int64), stats)


def init2(n, s_arr):
    global S_ARR
    setup(n)
    S_ARR = s_arr


def pass2(task):
    prefix, psum = task
    lines = []
    bad = 0
    for w in completions(prefix, psum):
        v = S_ARR[lex_rank(w)]
        ok, _ = sorted_rank(w)
        if ok:
            if v != NONE:
                bad += 1
            continue
        if v == NONE:
            bad += 1
            continue
        lines.append("%s %d\n" % (w, v))
    return "".join(lines).encode(), bad


def prefixes(n, depth):
    out = []

    def rec(cur, s):
        if s >= depth or s == n:
            out.append((cur, s))
            return
        rec(cur + "1", s + 1)
        if s + 2 <= n:
            rec(cur + "2", s + 2)

    rec("", 0)
    return out


def run(n, pool_size=4):
    t0 = time.time()
    setup(n)
    total = ncomp(n)
    tasks = prefixes(n, min(14, n - 2))
    s_arr = np.full(total, NONE, dtype=np.uint8)
    cover = np.zeros(total, dtype=np.uint8)
    stats = {}
    with Pool(pool_size, initializer=setup, initargs=(n,)) as pool:
        for ranks, svals, cov, st in pool.imap_unordered(pass1, tasks, chunksize=4):
            if np.any(s_arr[ranks] != NONE):
                stats["dup_s"] = stats.get("dup_s", 0) + 1
            s_arr[ranks] = svals
            np.add.at(cover, cov, 1)
            for key, val in st.items():
                stats[key] = stats.get(key, 0) + val
    partition_ok = bool(np.all(cover == 1))
    t1 = time.time()
    h = hashlib.sha256()
    bad = 0
    with Pool(pool_size, initializer=init2, initargs=(n, s_arr)) as pool:
        for chunk, b in pool.imap(pass2, tasks, chunksize=4):
            h.update(chunk)
            bad += b
    t2 = time.time()
    assigned = s_arr != NONE
    classes = [int(np.sum(s_arr == v)) for v in range(5)]
    e_n = int(np.sum(assigned))
    return {
        "n": n, "W": total, "E": e_n, "classes": classes, "invalid": stats.get("invalid", 0),
        "sha": h.hexdigest(), "partition_ok": partition_ok, "stats": stats, "bad_assign": bad,
        "t": (t1 - t0, t2 - t1)
    }


def main():
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24, 29, 34]
    out = []
    for n in ns:
        r = run(n)
        line = "n=%d |W_n|=%d |E_n|=%d classi=%s celle_non_valide=%d sha256=%s" % (
            r["n"], r["W"], r["E"], r["classes"], r["invalid"], r["sha"])
        extra = "  controlli: partizione_ok=%s stats=%s assegnazioni_errate=%d tempi=%.1fs+%.1fs" % (
            r["partition_ok"], r["stats"], r["bad_assign"], r["t"][0], r["t"][1])
        print(line)
        print(extra, flush=True)
        out.append(line)
        out.append(extra)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "c03_indip_s.txt"), "w") as fh:
        fh.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
