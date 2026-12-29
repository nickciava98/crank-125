"""Exact joint law on P_n of (flag [omega=0], lam_1, ell, omega, g) mod t, g = number of parts > omega, by dynamic
programming (no enumeration).  Checked against the enumeration files ../k26/forms_<n>.bin.
Usage: forms_law_t.py t n  -> law_t<t>_<n>.npy, shape (2,t,t,t,t), object integers"""
import sys
import numpy as np
t = int(sys.argv[1]); n = int(sys.argv[2]); K = n + 1
dt = object
# D[k, m, a, b]: partitions of m into parts in [2..j], a = #parts mod 5, b = #parts > k mod 5
D = np.zeros((K, n + 1, t, t), dtype=dt); D[:, 0, 0, 0] = 1
T = np.zeros((2, t, t, t, t), dtype=dt)
ks = np.arange(K); mk = n - ks                          # m = n - k
for k in range(1, K):                                  # mu empty: lam_1 = 1, ell = k, g = 0
    if mk[k] == 0: T[0, 1 % t, k % t, k % t, 0] += 1
for j in range(2, n + 1):
    old = D[ks, mk].copy()                             # value at m = n - k before adding part j
    big = (j > ks)                                     # part j counts in g
    for m in range(j, n + 1):
        prev = D[:, m - j]                             # (K,5,5)
        sh = np.roll(prev, 1, axis=1)
        sh[big] = np.roll(sh[big], 1, axis=2)
        D[:, m] += sh
    new = D[ks, mk]
    diff = new - old                                   # largest part exactly j
    for k in range(K):
        if mk[k] < j: continue
        f = 1 if k == 0 else 0
        for a in range(t):
            for b in range(t):
                v = diff[k, a, b]
                if v: T[f, j % t, (a + k) % t, k % t, b] += v
np.save(f'law_t{t}_{n}.npy', T)
print('n', n, 'total', T.sum())
