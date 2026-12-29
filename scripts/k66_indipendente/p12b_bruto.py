import itertools, json
from common import *

# enumerazione esplicita di ogni quintupla (kappa', n, k, m, pi) per K<=3
KB = 3
NMAX = 5 * KB + 4
cores = cores_by_size(NMAX)
parts = {r: list(partitions(r)) for r in range(NMAX // 5 + 1)}


def necklaces(k):
    for m in itertools.product(range(k + 1), repeat=4):
        s = sum(m)
        if s > k:
            continue
        mm = m + (k - s,)
        if min(mm) == 0 and sum(i * x for i, x in enumerate(mm)) % 5 == 0:
            yield mm


res = json.load(open("R1_dist.json"))
for K in range(KB + 1):
    N = 5 * K + 4
    v = {pr: [0] * 5 for pr in itertools.product(range(1, 5), repeat=2)}
    tot = 0
    for s in range(N + 1):
        for c in cores.get(s, []):
            for n in range(1, N + 1):
                for k in range(1, N + 1):
                    if (n * k) % 5 == 0 or s + n * k > N or (N - s - n * k) % 5:
                        continue
                    for m in necklaces(k):
                        for pi in parts[(N - s - n * k) // 5]:
                            tot += 1
                            for (al, j) in v:
                                v[(al, j)][(al * Q(c) + j * Q(m)) % 5] += 1
    same = all(v[pr] == res[str(K)]["pairs"][f"{pr[0]},{pr[1]}"] for pr in v)
    print(f"K={K} bruto |R1|={tot}  combacia con conteggio fattorizzato: {tot == res[str(K)]['tot'] and same}  (1,1)={v[(1,1)]}")
