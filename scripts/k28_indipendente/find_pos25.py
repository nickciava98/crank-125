# Search small coordinate subsets for a in (Z/25)^15 with a.S equidistributed mod 25 on P_n (to get positive test cases).
import sys, itertools, numpy as np
sys.path.insert(0, sys.path[0])
from ref import S, partitions
n = int(sys.argv[1])
V = np.array([S(l) for l in partitions(n)], dtype=np.int64); P = len(V)
grid = np.array(list(itertools.product(range(25), repeat=3)), dtype=np.int64).T  # 3 x 15625
found = 0
for sub in itertools.combinations(range(15), 3):
    X = (V[:, sub] @ grid) % 25
    for c in range(X.shape[1]):
        if np.all(np.bincount(X[:, c], minlength=25) == P // 25):
            a = [0] * 15
            for i, x in zip(sub, grid[:, c]): a[i] = int(x)
            print(a); found += 1
            if found >= 40: sys.exit()
print("found", found)
