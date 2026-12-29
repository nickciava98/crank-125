"""Brute force s=3, n=9: count equidistributed (a,f) for each canonical table, compare with fast canon."""
import itertools, subprocess, sys
import numpy as np
from brute import E, features
n = int(sys.argv[1])
ws = E(n)
fastout = subprocess.run([sys.path[0] + "/fast", "canon", "3", str(n)], capture_output=True, text=True).stdout
fastN = {}
for line in fastout.splitlines():
    if line.startswith("T "):
        p = line.split()
        fastN[tuple(p[1:4])] = int(p[6].split("=")[1])
P = np.array(list(itertools.product(range(5), repeat=9)), dtype=np.int64)  # a(6) + f(3)
bad = tot = 0
for key, fN in fastN.items():
    d = [[int(c) for c in k] for k in key]
    C, end = features(3, d, ws)
    M = np.zeros((len(ws), 9), dtype=np.int64)
    M[:, :6] = C
    M[np.arange(len(ws)), 6 + end] = 1
    st = (M @ P.T) % 5
    cnt = np.stack([(st == j).sum(0) for j in range(5)])
    b = int(np.all(cnt == cnt[0], axis=0).sum())
    tot += b
    if b != fN:
        bad += 1
        print("MISMATCH", key, b, fN)
print("s3 n", n, "tables", len(fastN), "brute total", tot, "mismatches", bad)
