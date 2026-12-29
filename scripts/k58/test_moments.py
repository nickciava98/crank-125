"""Check of cc_lift.pair_data against direct enumeration of the partitions of n (t = 5 and 7, small n).
For random (a0, b0): cnt[w], Y1[w], Y2[w] (moments of y = (c_1..c_{t-1}, m_0..m_{t-1}) mod t on {s0 = w mod t^2})
from the generating functions must equal the brute-force sums.  Also checks |core| = (t/2)|c|^2 + sum i c_i.
Usage: test_moments.py t n ntrials"""
import sys, os, random, subprocess
import numpy as np
t, n, ntr = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = ["cc_lift.py", str(t), str(n), "-", os.path.join(HERE, f"tmp_test_{t}_{n}"), "1"]
import cc_lift as C


def partitions(m, mx=None):
    if mx is None: mx = m
    if m == 0: yield (); return
    for k in range(min(m, mx), 0, -1):
        for p in partitions(m - k, k): yield (k,) + p


def decompose(lam):
    B = t * (-(-len(lam) // t)) if lam else 0
    beta = [lam[k] - (k + 1) + B for k in range(len(lam))] + [B - (k + 1) for k in range(len(lam), B)]
    runners = [[] for _ in range(t)]
    for x in beta: runners[x % t].append(x // t)
    c = [len(r) - B // t for r in runners]
    m = []
    for r in runners:
        r = sorted(r, reverse=True); L = len(r)
        m.append(sum(r[k] - (L - 1 - k) for k in range(L)))
    return c, m


random.seed(1)
parts = list(partitions(n))
data = []
for lam in parts:
    c, m = decompose(lam)
    core = n - t * sum(m)
    assert 2 * core == t * sum(x * x for x in c) + 2 * sum(i * x for i, x in enumerate(c)), (lam, c, m)
    data.append((c, m))
print(f"t={t} n={n}: {len(parts)} partitions, core size formula OK")
for trial in range(ntr):
    a0 = tuple([0] + [random.randrange(t) for _ in range(t - 1)])
    b0 = tuple(sorted(random.randrange(t) for _ in range(t)))
    cnt = np.zeros(C.T2, dtype=np.int64); Y1 = np.zeros((C.T2, C.D), dtype=np.int64); Y2 = np.zeros((C.T2, C.D, C.D), dtype=np.int64)
    for c, m in data:
        s0 = sum(a * x for a, x in zip(a0, c)) + sum(b * x for b, x in zip(b0, m))
        w = s0 % C.T2
        y = np.array([x % t for x in c[1:]] + [x % t for x in m], dtype=np.int64)
        cnt[w] += 1; Y1[w] += y; Y2[w] += np.outer(y, y)
    cnt %= t; Y1 %= t; Y2 %= t
    fn = C.OUT + f"_cmom_{t}_{n}.bin"
    if os.path.exists(fn): os.remove(fn)
    A = C.core_moments([a0[1:]])[0]
    Ahat = np.fft.fft(A.astype(np.float64), axis=1)
    Bhat = np.fft.fft(C.quotient_moments(b0).astype(np.float64), axis=1)
    g_cnt, g_Y1, g_Y2 = C.pair_data(Ahat, Bhat)
    ok = (g_cnt == cnt).all() and (g_Y1 == Y1).all() and (g_Y2 == Y2).all()
    print(f"  a0={a0} b0={b0}: {'OK' if ok else 'MISMATCH'}")
    assert ok
for f in os.listdir(HERE):
    if f.startswith(f"tmp_test_{t}_{n}"): os.remove(os.path.join(HERE, f))
print("ALL OK")
