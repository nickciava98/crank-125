import sys
from collections import Counter, defaultdict


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def rvec(lam):
    r = [0] * 5
    for i, L in enumerate(lam, start=1):
        for j in range(1, L + 1):
            r[(j - i) % 5] += 1
    return r


def c1_of(r):
    return (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5


def s_of(r):
    return r[0] - sum(r[i] * r[i] - r[i] * r[(i + 1) % 5] for i in range(5))


def c3_of(lam):
    m = len(lam)
    xs = [lam[j - 1] - j for j in range(1, m + 1)]
    d = [0] * 5
    for x in xs:
        d[x % 5] += 1
    dummy = [None] * 5
    for k in range(1, 6):
        y = -m - k
        dummy[y % 5] = y // 5
    tot = sum(x * (x // 5) for x in xs)
    tot -= sum(i * (d[i] * (d[i] + 1) // 2 + d[i] * dummy[i]) for i in range(1, 5))
    return tot % 5


def cell(lam):
    r = rvec(lam)
    c1 = c1_of(r)
    if s_of(r) % 5 == 0:
        c2 = (r[2] - r[3]) % 5
    else:
        c2 = c3_of(lam)
    return c1, c2


def abacus(lam):
    m = len(lam)
    B = 5 * (-(-m // 5)) if m > 0 else 5
    beta = [(lam[i - 1] if i <= m else 0) + B - i for i in range(1, B + 1)]
    runners = [[] for _ in range(5)]
    for b in beta:
        runners[b % 5].append(b // 5)
    return B, runners


def quotient(lam):
    B, runners = abacus(lam)
    Q = []
    for r in range(5):
        lv = sorted(runners[r])
        parts = sorted((l - j for j, l in enumerate(lv) if l - j > 0), reverse=True)
        Q.append(tuple(parts))
    return tuple(Q)


def core(lam):
    B, runners = abacus(lam)
    beta = sorted((5 * l + r for r in range(5) for l in range(len(runners[r]))), reverse=True)
    k = [beta[i - 1] - (B - i) for i in range(1, B + 1)]
    return tuple(x for x in k if x > 0)


def check_sigma(n):
    cells = defaultdict(Counter)
    tot = 0
    for lam in partitions(n):
        tot += 1
        cells[cell(lam)][quotient(lam)] += 1
    sizes = {c: sum(v.values()) for c, v in cells.items()}
    ok_size = len(cells) == 25 and all(s * 25 == tot for s in sizes.values())
    ok_sigma = True
    for c2 in range(5):
        base = cells[(0, c2)]
        for c1 in range(1, 5):
            if cells[(c1, c2)] != base:
                ok_sigma = False
    return tot, sizes, ok_size, ok_sigma


def dump(n, path):
    with open(path, "w") as f:
        for lam in partitions(n):
            c1, c2 = cell(lam)
            r = rvec(lam)
            q = quotient(lam)
            qs = "|".join(",".join(map(str, p)) for p in q)
            f.write("%s %d %d %d %d %s\n" % (",".join(map(str, lam)), c1, c2, s_of(r) % 5, c3_of(lam), qs))


def check_a(n):
    seen = {}
    bad = 0
    for lam in partitions(n):
        q = quotient(lam)
        v = (c3_of(lam) - sum(r * sum(q[r]) for r in range(5))) % 5
        k = core(lam)
        if k in seen and seen[k] != v:
            bad += 1
        seen.setdefault(k, v)
    return len(seen), bad, sorted(seen.items(), key=lambda t: sum(t[0]))


def core_from_charges(ns):
    lo = min(ns)
    counts = [c - lo + 10 for c in ns]
    beads = sorted((5 * l + r for r in range(5) for l in range(counts[r])), reverse=True)
    B = len(beads)
    k = [beads[i - 1] - (B - i) for i in range(1, B + 1)]
    return tuple(x for x in k if x > 0)


def check_b(maxsize):
    import itertools
    cores = set()
    R = 10
    for a in itertools.product(range(-R, R + 1), repeat=4):
        ns = list(a) + [-sum(a)]
        if 2.5 * sum(x * x for x in ns) > maxsize + 50:
            continue
        k = core_from_charges(ns)
        if sum(k) <= maxsize:
            cores.add(k)
    good = bad = 0
    for k in cores:
        if sum(k) % 5 == 4:
            if s_of(rvec(k)) % 5 == 0:
                good += 1
            else:
                bad += 1
    return len(cores), good, bad


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "sigma":
        n = int(sys.argv[2])
        tot, sizes, ok_size, ok_sigma = check_sigma(n)
        print("n=%d p(n)=%d celle=%d tutte=p/25:%s Sigma:%s" % (n, tot, len(sizes), ok_size, ok_sigma))
        print(" taglie:", sorted(set(sizes.values())))
    elif cmd == "dump":
        dump(int(sys.argv[2]), sys.argv[3])
    elif cmd == "a":
        n = int(sys.argv[2])
        ncores, bad, items = check_a(n)
        print("(a) n=%d nuclei=%d conflitti=%d" % (n, ncores, bad))
        for k, v in items:
            print("  |nucleo|=%d nucleo=%s valore=%d" % (sum(k), k, v))
    elif cmd == "b":
        ncores, good, bad = check_b(int(sys.argv[2]))
        print("(b) nuclei<=%s: %d; con taglia=4 mod 5: ok=%d fail=%d" % (sys.argv[2], ncores, good, bad))
