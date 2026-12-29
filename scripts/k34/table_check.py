"""Recheck of an exact table (table_<n0>_125.txt): class sizes from the enumeration file ../k26/forms_<n0>.bin
(independent of forms_law.py) and from the laws law_<n>.npy at other n.  Usage: table_check.py n0 n1 n2 ..."""
import sys
import numpy as np
n0 = int(sys.argv[1]); tab = {}
for line in open(f'table_{n0}_125.txt'):
    if line.startswith('#'):
        continue
    *k, c = map(int, line.split()); tab[tuple(k)] = c
try:
    H = np.fromfile(f'../k26/forms_{n0}.bin', dtype=np.uint32).reshape(5, 5, 125, 5).astype(np.int64)
    cnt = [0] * 125
    for l1, l, om, cr in zip(*np.nonzero(H)):
        f = 1 if om == 0 else 0; g = l if om == 0 else (cr + om) % 5
        cnt[tab[(f, l1, l, om % 5, g)]] += int(H[l1, l, om, cr])
    print(f'n = {n0} from the enumeration: class sizes {set(cnt)}')
except FileNotFoundError:
    pass
for n in map(int, sys.argv[2:]):
    L = np.load(f'law_{n}.npy', allow_pickle=True); c = [0] * 125
    for k, v in tab.items():
        c[v] += int(L[k])
    print(f'table_{n0} at n = {n}: equal classes {len(set(c)) == 1}, sizes from {min(c)} to {max(c)}, p(n)/125 = {sum(c) // 125}')
