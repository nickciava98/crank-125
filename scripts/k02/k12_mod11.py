# Row 6: the shape family for t = 11 at n = 116 (p(116) = 1 188 908 248; 121 | p(121k + 116)).
# Stats (values mod 121): crank, l, lambda1, BG, nlam, sumsq.  Level 11 exhaustive (exact DFT in Z[zeta_11]),
# level 121 on the lifts of the survivors (exact DFT in Z[omega_121]).
import os, sys, itertools, subprocess, numpy as np
from kdrv import pbound
HERE = os.path.dirname(os.path.abspath(__file__))
STATS = [1, 2, 3, 7, 9, 20]; NAMES = {1: "crank", 2: "l", 3: "lam1", 7: "BG", 9: "nlam", 20: "sumsq"}
t = 11; M = 121
def hist(n, spec, lin=None, procs=4):
    P = pbound(n); w = sorted(((P[n-l1][l1], l1) for l1 in range(1, n+1)), reverse=True)
    bins = [[0, []] for _ in range(procs)]
    for c, l1 in w:
        b = min(bins, key=lambda x: x[0]); b[0] += c; b[1].append(l1)
    ss = ",".join(f"{s}:{m}" for s, m in spec); extra = [";".join(",".join(map(str, v)) for v in lin)] if lin else []
    ps = []
    for i, (_, ls) in enumerate(bins):
        out = os.path.join(HERE, "cache", f"t11_{os.getpid()}_{i}.bin")
        ps.append((out, subprocess.Popen([os.path.join(HERE, "penum121"), str(n), out, ",".join(map(str, ls)), ss] + extra)))
    H = None
    for out, p in ps:
        assert p.wait() == 0
        h = np.fromfile(out, dtype=np.uint32).astype(np.int64); os.remove(out); H = h if H is None else H + h
    assert H.sum() == P[n][n]
    return H.reshape([m for _, m in spec])
def dft(A, k, step, Mc):
    """A: (t,..,t, Mc) coefficient arrays; DFT over the first k axes with zeta = omega^step."""
    for ax in range(k):
        parts = []
        for u in range(t):
            acc = 0
            for x in range(t):
                acc = acc + np.roll(np.take(A, x, axis=ax), (step*u*x) % Mc, axis=-1)
            parts.append(acc)
        A = np.stack(parts, axis=ax)
    return A
def zero(c, Mc):
    c = c.reshape(c.shape[:-1] + (t, Mc//t))
    return (c == c[..., :1, :]).all(axis=(-2, -1))
if __name__ == "__main__":
    n = int(sys.argv[1]); k = len(STATS)
    H = hist(n, [(s, t) for s in STATS])
    A = H[..., None] * np.eye(t, dtype=np.int64)[0]
    Z = zero(dft(A, k, 1, t), t)
    lines = sorted({a for a in itertools.product(range(t), repeat=k) if any(a) and Z[a] and a[next(i for i, x in enumerate(a) if x)] == 1})
    print(f"n={n}: lines mod 11 with a.X equidistributed: {len(lines)}", flush=True)
    for a in lines: print("   ", " + ".join(f"{c}*{NAMES[s]}" for c, s in zip(a, STATS) if c), flush=True)
    tot = 0
    for a in lines:
        L = [0]*21
        for c, s in zip(a, STATS): L[s] = c
        H2 = hist(n, [(100, M)] + [(s, t) for s in STATS], lin=[L])       # (121, 11^k)
        A2 = np.moveaxis(H2, 0, -1)
        Z2 = zero(dft(A2, k, M//t, M), M)
        nb = int(Z2.sum()); tot += nb
        print(f"  line {a}: {nb} lifts b in F_11^{k} equidistributed mod 121", flush=True)
    print("total mod-121 survivors:", tot)
