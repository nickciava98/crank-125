import sys, time, json, pickle
from multiprocessing import Pool
from collections import Counter, defaultdict
from common import *

def tasks(n):
    t = []
    for p1 in range(n, 0, -1):
        if p1 == n:
            t.append([p1])
        else:
            for p2 in range(min(p1, n - p1), 0, -1):
                t.append([p1, p2])
    return t

def work(args):
    n, prefix, want_hist = args
    sig = [0] * 25
    cells = {}
    for lam in partitions_prefix(n, prefix):
        s = sigma25(lam)
        sig[s] += 1
        if n > 24:
            sk, nb = skeleton(phi(lam), n)
            e = cells.get(sk)
            if e is None:
                e = cells[sk] = [nb, 0, [0] * 25] if want_hist else [nb, 0]
            e[1] += 1
            if want_hist:
                e[2][s] += 1
    return sig, cells

def run(n, want_hist):
    t0 = time.time()
    sig = [0] * 25
    cells = {}
    with Pool(8) as pool:
        for s, c in pool.imap_unordered(work, [(n, p, want_hist) for p in tasks(n)], chunksize=4):
            for i in range(25):
                sig[i] += s[i]
            for k, v in c.items():
                e = cells.get(k)
                if e is None:
                    cells[k] = v
                else:
                    e[1] += v[1]
                    if want_hist:
                        e[2] = [a + b for a, b in zip(e[2], v[2])]
    return sig, cells, time.time() - t0

if __name__ == "__main__":
    out = {}
    for n in (24, 49, 74):
        sig, cells, dt = run(n, n == 49)
        out[n] = {"sig": sig, "time": dt}
        if n > 24:
            with open("cells_%d.pkl" % n, "wb") as f:
                pickle.dump(cells, f)
            out[n]["ncells"] = len(cells)
        print(n, sum(sig), sig, "cells", len(cells), "%.1fs" % dt, flush=True)
    with open("acf_summary.json", "w") as f:
        json.dump(out, f)
