from common import *

MMAX = 30
cores = cores_by_size(MMAX)
# multiset delle cariche d per taglia di R
dR = {}
for r in range(MMAX + 1):
    cnt = {}
    for lam in partitions(r):
        d, _, _ = charges_of_partition(lam)
        cnt[d] = cnt.get(d, 0) + 1
    dR[r] = cnt
    # simmetria per coniugio d_i -> -d_{4-i}
    assert all(cnt.get(tuple(-d[4 - i] for i in range(5)), 0) == v for d, v in cnt.items())


def f(r, c, d):
    if r == 2:
        x = -2 * c[2] - 2 * c[3] - c[4] + 2 * d[1] - 2 * d[4]
    elif r == 3:
        x = -2 * c[2] + 2 * c[4] + d[1] + 2 * d[2] + 2 * d[3]
    elif r == 4:
        x = c[2] + c[3] - 2 * c[4] - 2 * d[1] + d[2] + d[3]
    return x % 5


for M in range(MMAX + 1):
    rs = [2, 3, 4] if M % 5 in (0, 1) else [M % 5]
    out = []
    tot = sum(len(cores.get(s, [])) * sum(dR[M - s].values()) for s in range(M + 1))
    for r in rs:
        v = [0] * 5
        for s in range(M + 1):
            for c in cores.get(s, []):
                for d, w in dR[M - s].items():
                    v[f(r, c, d)] += w
        out.append(f"f_{r}={v}{' EQ' if len(set(v))==1 else ' no'}")
    print(f"M={M} M%5={M%5} |B|={tot} " + "  ".join(out))
