# Brute-force check (numpy) of lift-mode output at small n.
import sys, re, random
import numpy as np
sys.path.insert(0, sys.path[0])
from ref import S, partitions
n = int(sys.argv[1]); relf = sys.argv[2]; outf = sys.argv[3]
rel = [l for l in open(relf).read().split("\n") if l.strip()]
keep = list(map(int, rel[0].split()))[1:]; KD = len(keep)
V = np.array([S(l) for l in partitions(n)], dtype=np.int64)
P = len(V); assert P % 25 == 0
rng = random.Random(5)
for line in open(outf):
    a0 = np.array(list(map(int, line.split("|")[0].split()[1:])), dtype=np.int64)
    alive_part = line.split("alive:")[1].split("|")[0].split()
    alive = set(int(x) for x in alive_part)
    cnt = int(line.split("alive_count")[1])
    def u_of(idx):
        u = np.zeros(15, dtype=np.int64)
        for j in range(KD): u[keep[j]] = (idx // 5 ** j) % 5
        return u
    # alive ones are truly equidistributed mod 25
    ok_alive = all(np.all(np.bincount((V @ (a0 + 5 * u_of(i))) % 25, minlength=25) == P // 25) for i in alive)
    # random coordinate subspace of dimension 7: brute set vs alive restricted
    sub = sorted(rng.sample(range(KD), 7))
    idxs = []
    for t in range(5 ** 7):
        idx = 0
        for k, j in enumerate(sub): idx += ((t // 5 ** k) % 5) * 5 ** j
        idxs.append(idx)
    U = np.zeros((15, len(idxs)), dtype=np.int64)
    for c, idx in enumerate(idxs): U[:, c] = u_of(idx)
    X = (V @ (a0[:, None] + 5 * U)) % 25
    brute = set()
    for c in range(X.shape[1]):
        if np.all(np.bincount(X[:, c], minlength=25) == P // 25): brute.add(idxs[c])
    sub_alive = {i for i in alive if i in set(idxs)} if cnt <= 5000 else None
    print(a0.tolist(), "alive_count", cnt, "alive_true", ok_alive, "subspace", sub, "brute", len(brute),
          "match", (brute == sub_alive) if sub_alive is not None else "n/a(>5000 listed)")
