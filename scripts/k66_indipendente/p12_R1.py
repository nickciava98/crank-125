import itertools, json
from common import *

KMAX = 40
NMAX = 5 * KMAX + 4
cores = cores_by_size(NMAX)
# distribuzione di Q(c) per taglia
cq = [[0] * 5 for _ in range(NMAX + 1)]
for s, lst in cores.items():
    for c in lst:
        cq[s][Q(c)] += 1
nd = necklace_dist(NMAX)
p = partitions_count(NMAX)


def R1_dist(K):
    N = 5 * K + 4
    # D[a][b] = numero di oggetti con Q(c)=a, Q(m)=b
    D = [[0] * 5 for _ in range(5)]
    for s in range(N + 1):
        if not any(cq[s]):
            continue
        for t in range(1, N - s + 1):
            if t % 5 == 0 or (N - s - t) % 5:
                continue
            pi = p[(N - s - t) // 5]
            for k in range(1, t + 1):
                if t % k:
                    continue
                for a in range(5):
                    if cq[s][a]:
                        for b in range(5):
                            D[a][b] += cq[s][a] * nd[k][b] * pi
    return D


res = {}
claimed = [37, 679, 4990, 22625, 80160, 227632, 584335, 1328780, 2851750]
for K in range(KMAX + 1):
    D = R1_dist(K)
    tot = sum(map(sum, D))
    line = {"tot": tot, "pairs": {}}
    for al in range(1, 5):
        for j in range(1, 5):
            v = [0] * 5
            for a in range(5):
                for b in range(5):
                    v[(al * a + j * b) % 5] += D[a][b]
            line["pairs"][f"{al},{j}"] = v
    res[K] = line
    eq = [pr for pr, v in line["pairs"].items() if len(set(v)) == 1]
    extra = ""
    if K < len(claimed):
        extra = f" atteso {claimed[K]} {'OK' if claimed[K]==tot else 'DIVERSO'}"
    print(f"K={K} K%5={K%5} |R1|={tot}{extra} coppie equidistribuite: {len(eq)}/16 {'' if len(eq) in (0,16) else eq}")
    if K <= 2 or (K % 5 in (0, 1) and K <= 6):
        print("   esempio (1,1):", line["pairs"]["1,1"])
json.dump(res, open("R1_dist.json", "w"))
