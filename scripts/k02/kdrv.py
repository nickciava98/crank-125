# Driver: parallel penum runs, balanced by largest part; returns the summed joint histogram.
import subprocess, numpy as np, os, sys, hashlib
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "cache"); os.makedirs(CACHE, exist_ok=True)
def ncpu():
    try: return max(1, int(open(os.environ.get("CPUS_FILE", "cpu-share")).read().strip()))
    except Exception: return 4
def pbound(n):
    # P[m][k] = partitions of m with parts <= k
    P = [[0]*(n+1) for _ in range(n+1)]
    for k in range(n+1): P[0][k] = 1
    for m in range(1, n+1):
        for k in range(1, n+1):
            P[m][k] = P[m][k-1] + (P[m-k][k] if k <= m else 0)
    return P
def hist(n, spec, procs=None, lin=None):
    """spec: list of (stat, modulus). Returns numpy array shaped by moduli (uint64 counts)."""
    key = hashlib.sha1(f"{n}|{spec}|{lin}".encode()).hexdigest()[:16]
    fn = os.path.join(CACHE, f"h{n}_{key}.npy")
    if os.path.exists(fn): return np.load(fn)
    procs = procs or int(os.environ.get("K02_PROCS", 0)) or ncpu()
    P = pbound(n)
    w = sorted(((P[n-l1][l1], l1) for l1 in range(1, n+1)), reverse=True)
    bins = [[0, []] for _ in range(procs)]
    for c, l1 in w:
        b = min(bins, key=lambda x: x[0]); b[0] += c; b[1].append(l1)
    ss = ",".join(f"{s}:{m}" for s, m in spec)
    extra = [";".join(",".join(str(c) for c in v) for v in lin)] if lin else []
    ps = []
    for i, (_, ls) in enumerate(bins):
        if not ls: continue
        out = os.path.join(CACHE, f"tmp_{os.getpid()}_{i}.bin")
        ps.append((out, subprocess.Popen([os.path.join(HERE, "penum"), str(n), out, ",".join(map(str, ls)), ss] + extra, stderr=subprocess.DEVNULL)))
    H = None
    for out, p in ps:
        assert p.wait() == 0
        h = np.fromfile(out, dtype=np.uint32).astype(np.uint64); os.remove(out)
        H = h if H is None else H + h
    H = H.reshape([m for _, m in spec])
    assert int(H.sum()) == P[n][n], "partition count"
    np.save(fn, H)
    return H
