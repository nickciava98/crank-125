import sys, random
from collections import Counter, defaultdict
from functools import lru_cache

def words(n):
    out = []
    def rec(pref, s):
        if s == n:
            out.append(pref); return
        rec(pref + '1', s + 1)
        if s + 2 <= n:
            rec(pref + '2', s + 2)
    rec('', 0)
    return out

def fib(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a

def runs(w):
    parts = w.split('2')
    return len(parts[0]), [len(p) for p in parts[1:]]

def is_ordered(w):
    _, t = runs(w)
    return all(t[i] <= t[i + 1] for i in range(len(t) - 1))

def psi(w):
    a, t = runs(w)
    return tuple(sorted([1] * a + [x + 2 for x in t], reverse=True))

def crank(lam):
    om = lam.count(1)
    if om == 0:
        return max(lam) if lam else 0
    return sum(1 for x in lam if x > om) - om

def prefix_sums(w):
    s, ps = 0, [0]
    for ch in w:
        s += int(ch); ps.append(s)
    return ps

def pieces(w, z, K):
    ps = prefix_sums(w)
    cuts = set(ps)
    F = [j for j in range(K + 1) if z * j in cuts and z * j + z - 1 in cuts]
    assert F, ("F vuoto", w)
    L, R = min(F), max(F)
    if L < R:
        pcs = [(z * L + 1, z * L + z - 1), (z * R + 1, z * R + z - 1)]
    else:
        pcs = []
        if L >= 1:
            pcs.append((z * (L - 1) + 1, z * (L - 1) + z - 2))
        pcs.append((z * L + 1, z * L + z - 1))
        for d in (1, 2):
            if L + d <= K:
                pcs.append((z * (L + d) + 2, z * (L + d) + z - 1))
    # cut check and decomposition
    idx = {s: i for i, s in enumerate(ps)}
    skel, key, prev = [], [], 0
    for (a, b) in pcs:
        assert a - 1 in cuts and b in cuts, ("pezzo non coperto", w, (a, b))
        i, j = idx[a - 1], idx[b]
        skel.append(w[prev:i]); key.append(w[i:j]); prev = j
    skel.append(w[prev:])
    return tuple(pcs), tuple(skel), tuple(key)

def N(s):
    return fib(s + 1)

def build_cells(n, z, K):
    W = words(n)
    cells = defaultdict(list)
    for w in W:
        pcs, skel, key = pieces(w, z, K)
        cells[(pcs, skel)].append((key, w))
    ok = True
    for (pcs, skel), mem in cells.items():
        size = 1
        for (a, b) in pcs:
            size *= N(b - a + 1)
        if len(mem) != size or len(set(k for k, _ in mem)) != size:
            ok = False
        mem.sort()
    return W, cells, ok

def complete(cells, T, inA, val):
    """inA(w)->bool, val(w)->residue for w in A. Returns (u dict on complement, all_valid, maxratio)"""
    u, valid, maxr = {}, True, 0.0
    for mem in cells.values():
        m = len(mem) // T
        V = Counter(val(w) for _, w in mem if inA(w))
        nA = sum(V.values())
        maxr = max(maxr, nA / m)
        if any(c > m for c in V.values()):
            valid = False
            continue
        comp = []
        for i in range(T):
            comp += [i] * (m - V.get(i, 0))
        rest = [w for _, w in mem if not inA(w)]
        assert len(rest) == len(comp)
        for w, x in zip(rest, comp):
            u[w] = x
    return u, valid, maxr

def run(label, T, z, K, sigma):
    n = z * K + z - 1
    W, cells, partok = build_cells(n, z, K)
    Fn1 = fib(n + 1)
    print(f"== {label}: T={T} z={z} K={K} n={n} |W_n|={len(W)} (F(n+1)={Fn1})")
    divok = all(len(m) % T == 0 for m in cells.values())
    print(f"  celle={len(cells)} partizione/chiusura OK={partok and sum(len(m) for m in cells.values())==len(W)} T|C per tutte={divok}")
    print(f"  taglie celle: {dict(Counter(len(m) for m in cells.values()))}")
    ordered = {w: is_ordered(w) for w in W}
    sig = {w: sigma(psi(w)) % T for w in W if ordered[w]}
    s, valid, maxr = complete(cells, T, lambda w: ordered[w], lambda w: sig[w])
    print(f"  max ordinate/m = {maxr:.4f}  tutte valide={valid}")
    if not valid:
        print("  FALLITO: celle non valide"); return False
    E = [w for w in W if not ordered[w]]
    cs = Counter(s[w] for w in E); co = Counter(sig.values())
    idok = all(T * (co[i] + cs[i]) == Fn1 for i in range(T))
    print(f"  |O_n|={len(sig)} |E_n|={len(E)}")
    print(f"  classi sigma su O_n: {[co[i] for i in range(T)]}")
    print(f"  classi s_sigma su E_n: {[cs[i] for i in range(T)]}")
    print(f"  identita T(#sigma=i + #s=i)=F(n+1) per ogni i: {idok}")
    # ritorno
    back, valid2, _ = complete(cells, T, lambda w: not ordered[w], lambda w: s[w])
    retok = valid2
    mono_ok = True
    for mem in cells.values():
        ys = [w for _, w in mem if ordered[w]]
        if Counter(back[y] for y in ys) != Counter(sig[y] for y in ys):
            retok = False
    print(f"  ritorno: validita={valid2}, stesso multinsieme in ogni cella={retok}")
    res = partok and divok and valid and idok and retok
    print(f"  ESITO: {'OK' if res else 'FALLITO'}")
    return res

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

if __name__ == '__main__':
    which = sys.argv[1]
    if which == '1':
        run("controllo 1 crank", 7, 8, 2, crank)
    elif which == '2':
        run("controllo 2 crank", 11, 10, 2, crank)
    elif which == '3':
        run("controllo 3a parti+max", 25, 25, 0, lambda l: len(l) + max(l))
        P = list(partitions(24))
        idx1 = {p: i for i, p in enumerate(P)}
        run("controllo 3b indice (ordine lessicografico decrescente)", 25, 25, 0, lambda l: idx1[l])
        Q = P[:]; random.Random(12345).shuffle(Q)
        idx2 = {p: i for i, p in enumerate(Q)}
        run("controllo 3c indice (ordine casuale, seed 12345)", 25, 25, 0, lambda l: idx2[l])
    elif which == '4':
        n = 14
        W, cells, partok = build_cells(n, 5, 2)
        print(f"== controllo 4: T=5 z=5 K=2 n=14 |W|={len(W)} celle={len(cells)} partizione OK={partok}")
        dist = Counter((len(m), sum(is_ordered(w) for _, w in m)) for m in cells.values())
        print("  (taglia, ordinate): numero celle =", dict(sorted(dist.items())))
        bad = sum(1 for m in cells.values() if sum(is_ordered(w) for _, w in m) > len(m) // 5)
        print(f"  celle con ordinate > m: {bad}")
        for m in cells.values():
            if any(w == '1' * 14 for _, w in m):
                no = sum(is_ordered(w) for _, w in m)
                print(f"  cella di 1^14: membri={len(m)} ordinate={no} -> {'OK' if (len(m), no) == (25, 9) else 'FALLITO'}")
                print("   ordinate:", [w for _, w in m if is_ordered(w)])
    elif which == '5':
        def H(Nn):
            c = 0
            for w in words(Nn):
                _, t = runs(w)
                if all(t[i] <= t[i + 1] for i in range(len(t) - 2)):
                    c += 1
            return c
        h23, h24 = H(23), H(24)
        O24 = sum(is_ordered(w) for w in words(24))
        p24 = sum(1 for _ in partitions(24))
        lhs, rhs = 25 * h24 * O24, fib(25) ** 2
        print(f"== controllo 5: H(23)={h23} (atteso 3507) H(24)={h24} (atteso 4509) O(24)={O24} p(24)={p24} (atteso 1575)")
        print(f"  25*H(24)*O(24)={lhs}  F(25)^2={rhs}  <= : {lhs <= rhs}")
        ok = h23 == 3507 and h24 == 4509 and O24 == p24 == 1575 and lhs <= rhs
        print(f"  ESITO: {'OK' if ok else 'FALLITO'}")
