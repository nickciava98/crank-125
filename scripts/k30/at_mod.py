"""a_t(N) mod t^2 (and t^3) on 24N = 1 mod t^2, t = 7, 11, N <= L.  a_t = [q^N] E(q^t)^t / E(q), computed mod t^4.
Usage: python3 at_mod.py t L"""
import sys
import numpy as np
t, L = int(sys.argv[1]), int(sys.argv[2]); MOD = t**4
pl = [0]*(L+1); pl[0] = 1
pent = []; k = 1
while True:
    g1, g2 = k*(3*k-1)//2, k*(3*k+1)//2
    if g1 > L: break
    s = 1 if k % 2 else -1; pent += [(g1, s), (g2, s)]; k += 1
for n in range(1, L+1):
    acc = 0
    for g, s in pent:
        if g > n: break
        acc += s*pl[n-g]
    pl[n] = acc % MOD
E = np.zeros(L+1, dtype=np.int64); E[0] = 1     # E(q^t)^t
for _ in range(t):
    for k in range(t, L+1, t): E[k:] = (E[k:] - E[:L+1-k]) % MOD
a = np.convolve(np.array(pl, dtype=np.int64), E)[:L+1] % MOD
for T in (t*t, t**3):
    idx = [N for N in range(L+1) if (24*N - 1) % T == 0]
    bad = [N for N in idx if a[N] % T]
    print(f"t={t}: N <= {L} with 24N = 1 mod {T}: {len(idx)}; a_t(N) not = 0 mod {T}: {len(bad)} {bad[:5]}")
