# Independent check of penum statistics for small n (Python, separate implementation).
import subprocess, numpy as np, itertools, sys
def parts(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for p in range(min(n, m), 0, -1):
        for r in parts(n-p, p): yield (p,)+r
def core5(lam):
    # remove 5-rim hooks repeatedly via beta-set moves: core by sliding beads down on each runner
    l = len(lam); B = 5*((l+4)//5) or 5
    beta = sorted([ (lam[i] if i < l else 0) - (i+1) + B for i in range(B)])
    runners = [[b for b in beta if b % 5 == r] for r in range(5)]
    q = []
    corebeta = []
    for r in range(5):
        lv = sorted(b//5 for b in runners[r])
        q.append(sum(x - k for k, x in enumerate(lv)))
        corebeta += [5*k + r for k in range(len(lv))]
    corebeta.sort(reverse=True)
    core = [b - (B-1-i) for i, b in enumerate(corebeta)]  # beta_i = lambda_i - i + B with i from 1
    core = [b + 0 for b in core]
    core = [c for c in core if c > 0]
    ch = [len(runners[r]) - B//5 for r in range(5)]
    return core, ch, q
def stats(lam):
    l = len(lam); l1 = lam[0]; om = lam.count(1)
    crank = l1 if om == 0 else sum(1 for x in lam if x > om) - om
    d = sum(1 for i, x in enumerate(lam) if x >= i+1)
    bg = sum((1 if i % 2 == 0 else -1) for i, x in enumerate(lam) if x % 2)
    core, ch, q = core5(lam)
    assert sum(core) + 5*sum(q) == sum(lam), (lam, core, q)
    X = [l1-l, crank, l, l1, d, om, len(set(lam)), bg, sum(x % 2 for x in lam), sum(i*x for i, x in enumerate(lam))] + ch + q + [sum(x*x for x in lam)]
    return [x % 125 for x in X]
bad = 0
for n in (9, 14, 19, 24):
    for s in range(21):
        subprocess.run(["./penum", str(n), "/tmp/_k02.bin", ",".join(map(str, range(1, n+1))), f"{s}:125"], check=True, capture_output=True)
        H = np.fromfile("/tmp/_k02.bin", dtype=np.uint32).astype(np.uint64)
        R = np.zeros(125, dtype=np.uint32).astype(np.uint64)
        for lam in parts(n): R[stats(list(lam))[s]] += 1
        if not (H == R).all(): bad += 1; print("MISMATCH", n, s)
print("mismatches:", bad)
