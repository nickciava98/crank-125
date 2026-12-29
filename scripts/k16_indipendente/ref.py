# Reference implementation (direct definitions) of the 15 statistics.
import sys

def partitions(n, m=None):
    if m is None: m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def remove_5hooks(lam):
    # remove rim hooks of length 5 until none left; return core (via hook lengths on the diagram)
    lam = list(lam)
    while True:
        conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
        found = None
        for i in range(len(lam)):
            for j in range(lam[i]):
                h = lam[i] - j + conj[j] - i - 1
                if h == 5:
                    found = (i, j); break
            if found: break
        if not found:
            return tuple(lam)
        i, j = found
        # remove rim hook from cell (i,j): rows i..r where r = conj[j]-1 (arm/leg), new rows
        r = conj[j] - 1
        new = lam[:]
        # rim hook: for rows k=i..r, new[k] = max(lam[k+1]-1, j) style: standard formula
        for k in range(i, r + 1):
            nxt = lam[k + 1] - 1 if k + 1 <= r else j
            new[k] = max(nxt, j) if k < r else j
        # correct formula: new[k] = lam[k+1]-1 for k in i..r-1, new[r] = j
        for k in range(i, r):
            new[k] = lam[k + 1] - 1
        new[r] = j
        assert sum(new) == sum(lam) - 5, (lam, new)
        assert all(new[k] >= new[k + 1] for k in range(len(new) - 1)), (lam, new)
        lam = [x for x in new if x > 0]

def stats(lam):
    l = len(lam)
    w = lam.count(1)
    crank = lam[0] if w == 0 else sum(1 for x in lam if x > w) - w
    l1 = lam[0] if l else 0
    durf = max([d for d in range(1, l + 1) if lam[d - 1] >= d], default=0)
    dist = len(set(lam))
    bg = sum((1 if i % 2 == 1 else -1) for i, x in enumerate(lam, 1) if x % 2 == 1)
    odd = sum(1 for x in lam if x % 2)
    nlam = sum((i - 1) * x for i, x in enumerate(lam, 1))
    sumsq = sum(x * x for x in lam)
    B = 5 * ((l + 4) // 5) if l > 0 else 5
    beta = [(lam[i - 1] if i <= l else 0) - i + B for i in range(1, B + 1)]
    c = [sum(1 for b in beta if b % 5 == r) - B // 5 for r in range(4)]
    core = remove_5hooks(lam)
    return (crank, l, l1, durf, w, dist, bg, odd, nlam, sumsq, c[0], c[1], c[2], c[3], len(core))

if __name__ == "__main__":
    n = int(sys.argv[1])
    for lam in partitions(n):
        print(" ".join(map(str, stats(lam))))
