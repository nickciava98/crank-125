# Reference implementation of S(lambda), straightforward from definitions
import sys

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def core5(lam):
    # remove border strips of length 5 via hook lengths in the Young diagram, repeatedly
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
        if not found: return lam
        i, j = found
        # remove the rim hook from cell (i,j): via beta numbers (first-column hook lengths)
        L = len(lam)
        beta = [lam[k] - k + L - 1 for k in range(L)]
        b = lam[i] - i + L - 1
        nb = b - 5
        assert nb not in beta
        beta = sorted([x for x in beta if x != b] + ([nb] if nb >= 0 else []), reverse=True)
        if nb < 0: raise Exception("bad")
        L2 = len(beta)
        lam = [beta[k] + k - (L2 - 1) for k in range(L2)]
        lam = [x for x in lam if x > 0]

def S(lam):
    l = len(lam)
    om = sum(1 for x in lam if x == 1)
    l1 = lam[0] if l else 0
    crank = l1 if om == 0 else sum(1 for x in lam if x > om) - om
    durfee = max([d for d in range(0, l + 1) if d == 0 or lam[d - 1] >= d])
    dist = len(set(lam))
    bg = sum((1 if i % 2 == 1 else -1) for i, x in enumerate(lam, 1) if x % 2 == 1)
    odd = sum(1 for x in lam if x % 2)
    nlam = sum((i - 1) * x for i, x in enumerate(lam, 1))
    sumsq = sum(x * x for x in lam)
    B = 5 * ((l + 4) // 5) if l > 0 else 5
    beta = [(lam[i - 1] if i <= l else 0) - i + B for i in range(1, B + 1)]
    c = [sum(1 for b in beta if b % 5 == r) - B // 5 for r in range(5)]
    lk = len(core5(lam))
    return (crank, l, l1, durfee, om, dist, bg, odd, nlam, sumsq, c[0], c[1], c[2], c[3], lk)

if __name__ == "__main__":
    n = int(sys.argv[1])
    for lam in partitions(n):
        print(" ".join(map(str, S(lam))))
