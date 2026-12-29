import sys, itertools
from collections import defaultdict, Counter
import numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, pvec
n = int(sys.argv[1]); p = pvec(n); print(n, p[n], p[n] % 125, (p[n]//125) % 25)
t = p[n] // 125
cores = []
for size, c in cores_upto(5, n):
    if (n - size) % 5 == 0:
        kap = from_abacus(list(c), [()] * 5, 5)
        cores.append(((n - size) // 5, tuple(x % 5 for x in rvec(kap, 5))))
S = max(s for s, _ in cores)
L = [defaultdict(int) for _ in range(S + 1)]; L[0][()] = 1
for i in range(5):
    new = [defaultdict(int) for _ in range(S + 1)]
    for a in range(S + 1):
        for key, x in L[a].items():
            for m in range(S - a + 1):
                new[a + m][key + (m % 5,)] += x * p[m]
    L = new
# full rm cells
cells = defaultdict(int)
for s, r in cores:
    for key, x in L[s].items():
        cells[(s % 5, r, key)] += x
w = list(cells.values())
print('rm cells', len(w), 'residues mod 5', Counter(x % 5 for x in w), 'mod 25 nonzero', sum(1 for x in w if x % 25))
