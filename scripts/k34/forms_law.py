"""Exact joint law on P_n of (flag [omega=0], lam_1, ell, omega, g) mod 5, g = number of parts > omega, by dynamic
programming (no enumeration).  Checked against the enumeration files ../k26/forms_<n>.bin.
Usage: forms_law.py n  -> law_<n>.npy, shape (2,5,5,5,5), int64 (object if it overflows)"""
import sys
import numpy as np
n = int(sys.argv[1]); K = n + 1                       # omega = k = 0..n
dt = object if n > 380 else np.int64
# D[k, m, a, b]: partitions of m into parts in [2..j], a = #parts mod 5, b = #parts > k mod 5
D = np.zeros((K, n + 1, 5, 5), dtype=dt); D[:, 0, 0, 0] = 1
T = np.zeros((2, 5, 5, 5, 5), dtype=dt)
ks = np.arange(K); mk = n - ks                          # m = n - k
for k in range(1, K):                                  # mu empty: lam_1 = 1, ell = k, g = 0
    if mk[k] == 0: T[0, 1, k % 5, k % 5, 0] += 1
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
        for a in range(5):
            for b in range(5):
                v = diff[k, a, b]
                if v: T[f, j % 5, (a + k) % 5, k % 5, b] += v
np.save(f'law_{n}.npy', T)
print('n', n, 'total', T.sum())
try:
    H = np.fromfile(f'../k26/forms_{n}.bin', dtype=np.uint32).reshape(5, 5, 125, 5).astype(np.int64)
    R = np.zeros((2, 5, 5, 5, 5), dtype=np.int64)
    for l1, l, om, cr in zip(*np.nonzero(H)):
        f = 1 if om == 0 else 0; g = l if om == 0 else (cr + om) % 5
        R[f, l1, l, om % 5, g] += H[l1, l, om, cr]
    print('check against enumeration:', bool((R == T.astype(np.int64)).all()))
except FileNotFoundError:
    pass
