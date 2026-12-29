"""Prop. B / Remark: f on the constant part of B, fibre by fibre in S (5-quotient of R), and the map g.
Coordinates x = (c1..c4, d1..d4): charges of kappa'' and of rho0 (c0 = -(c1+..+c4))."""
import itertools
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as Fr

import numpy as np

MMAX = 32


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def abacus(lam):
    l = len(lam)
    B = 5 * ((l + 4) // 5)
    pos = [(lam[j] if j < l else 0) - (j + 1) + B for j in range(B)]
    runners = [sorted([(x - i) // 5 for x in pos if x % 5 == i]) for i in range(5)]
    charges = [len(runners[i]) - B // 5 for i in range(5)]
    quot = []
    for r in runners:  # beads at levels r (sorted); partition = gaps below each bead
        parts = sorted([lev - k for k, lev in enumerate(r)], reverse=True)
        quot.append(tuple(x for x in parts if x > 0))
    return charges, tuple(quot)


def csize(n):
    return Fr(5, 2) * sum(x * x for x in n) + sum(i * x for i, x in enumerate(n))


cores = defaultdict(list)
R = range(-6, 7)
for a, b, c, d in itertools.product(R, R, R, R):
    n = (-(a + b + c + d), a, b, c, d)
    s = csize(n)
    if s <= MMAX:
        cores[int(s)].append(n)


def f(M, c, d):
    r = M % 5
    if r == 2:
        v = -2 * c[2] - 2 * c[3] - c[4] + 2 * d[1] - 2 * d[4] + 1
    elif r == 3:
        v = -2 * c[2] + 2 * c[4] + d[1] + 2 * d[2] + 2 * d[3]
    else:
        v = c[2] + c[3] - 2 * c[4] - 2 * d[1] + d[2] + d[3]
    return v % 5


out = []
# sanity of the abacus: |R| = |rho0| + 5|S| and core of a core is itself
for n in range(0, 16):
    for lam in partitions(n):
        ch, q = abacus(lam)
        assert csize(ch) + 5 * sum(sum(x) for x in q) == n
out.append("abacus check |R| = |rho0| + 5|S| for |R| <= 15: OK")

Rs = {n: [(lam,) + abacus(lam) for lam in partitions(n)] for n in range(MMAX + 1)}
allgood = True
for M in range(2, MMAX + 1):
    if M % 5 not in (2, 3, 4):
        continue
    fib = defaultdict(Counter)
    tot = Counter()
    for r in range(M + 1):
        for lam, d, S in Rs[r]:
            for c in cores[M - r]:
                v = f(M, c, d)
                fib[S][v] += 1
                tot[v] += 1
    badfib = [S for S, C in fib.items() if len({C[v] for v in range(5)}) != 1]
    ok = not badfib and len({tot[v] for v in range(5)}) == 1
    allgood &= ok
    out.append(f"B_fixed M={M}: |B_fixed|={sum(tot.values())} classes {[tot[v] for v in range(5)]} fibres S={len(fib)} "
               f"non-equidistributed fibres={len(badfib)} {'OK' if ok else 'FAIL'}")
out.append(f"f equidistributed on every fibre S and on the total for all M<= {MMAX}, M=2,3,4 mod 5: {allgood}")

# --- g: automorphisms of L' = {x in A4xA4 : sum i (c_i + d_i) = 0 mod 5} via PARI qfauto
gp = ("G=matconcat(matdiagonal([matid(4)+matrix(4,4,i,j,1),matid(4)+matrix(4,4,i,j,1)]));"
      "B=matid(8);B[1,1]=5;w=[1,2,3,4,1,2,3,4];for(j=2,8,B[1,j]=-w[j]);"
      "a=qfauto(B~*G*B);print(a[1]);for(k=1,#a[2],print(Vec(B*a[2][k]*B^-1)));")
res = subprocess.run(["gp", "-q", "-D", "parisize=200000000"], input=gp, capture_output=True, text=True).stdout.split("\n")
order = int(res[0])
# parse gp column-vector-of-rows output robustly: use Vec(...) of a matrix prints columns; re-run with explicit rows
gp2 = ("G=matconcat(matdiagonal([matid(4)+matrix(4,4,i,j,1),matid(4)+matrix(4,4,i,j,1)]));"
       "B=matid(8);B[1,1]=5;w=[1,2,3,4,1,2,3,4];for(j=2,8,B[1,j]=-w[j]);"
       "a=qfauto(B~*G*B);for(k=1,#a[2],A=B*a[2][k]*B^-1;for(i=1,8,print1(Vec(A[i,]),\";\"));print());")
res2 = subprocess.run(["gp", "-q"], input=gp2, capture_output=True, text=True).stdout.strip().split("\n")
mats = []
for line in res2:
    rows = [r for r in line.strip().split(";") if r]
    mats.append(np.array([[Fr(x) for x in r.strip("[]").split(",")] for r in rows], dtype=object))
out.append(f"qfauto: |Aut(L')| = {order}, generators {len(mats)}")

I8 = np.array([[Fr(int(i == j)) for j in range(8)] for i in range(8)], dtype=object)


def key(A):
    return tuple(A.flatten())


group = {key(I8): I8}
frontier = [I8]
while frontier:
    new = []
    for A in frontier:
        for g in mats:
            C = A.dot(g)
            k = key(C)
            if k not in group:
                group[k] = C
                new.append(C)
    frontier = new
out.append(f"group closure: {len(group)} elements")

xs = np.array([Fr(1, 5), Fr(0), Fr(-1, 5), Fr(-2, 5)] * 2, dtype=object)  # centre (-v,-v)
Lbasis = [np.array([5, 0, 0, 0, 0, 0, 0, 0])] + [np.array([-w if i == 0 else int(i == j) for i in range(8)])
                                                  for j, w in zip(range(1, 8), [2, 3, 4, 1, 2, 3, 4])]


def rank_mod5(rows):
    M_ = [list(map(lambda z: int(z) % 5, r)) for r in rows]
    rk = 0
    ncol = len(M_[0]) if M_ else 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(M_)) if M_[i][col] % 5), None)
        if piv is None:
            continue
        M_[rk], M_[piv] = M_[piv], M_[rk]
        inv = pow(M_[rk][col], -1, 5)
        M_[rk] = [(x * inv) % 5 for x in M_[rk]]
        for i in range(len(M_)):
            if i != rk and M_[i][col]:
                fac = M_[i][col]
                M_[i] = [(x - fac * y) % 5 for x, y in zip(M_[i], M_[rk])]
        rk += 1
    return rk


def fcoef(M):
    r = M % 5
    a = [0] * 8
    if r == 2:
        a[1], a[2], a[3], a[4], a[7], a0 = -2, -2, -1, 2, -2, 1
    elif r == 3:
        a[1], a[3], a[4], a[5], a[6], a0 = -2, 2, 1, 2, 2, 0
    else:
        a[1], a[2], a[3], a[4], a[5], a[6], a0 = 1, 1, -2, -2, 1, 1, 0
    return np.array(a, dtype=object), a0


def fx(M, x):
    a, a0 = fcoef(M)
    return int((a.dot(x) + a0)) % 5


for M in (2, 3, 4):
    x0 = None
    for s in range(M, MMAX, 5):  # a pair with total = M mod 5
        for t in range(s + 1):
            if cores[t] and cores[s - t]:
                c, d = cores[t][0], cores[s - t][0]
                x0 = np.array([Fr(v) for v in list(c[1:]) + list(d[1:])], dtype=object)
                break
        if x0 is not None:
            break
    n5 = n_exist = 0
    good_given = []
    for A in group.values():
        P = A
        for _ in range(4):
            P = P.dot(A)
        if key(P) != key(I8) or key(A) == key(I8):
            continue
        gx0 = A.dot(x0 - xs) + xs
        if any(v.denominator != 1 for v in gx0):
            continue
        n5 += 1
        cols = [A.dot(y) - y for y in Lbasis]
        u = gx0 - x0
        if rank_mod5(cols + [u]) > rank_mod5(cols):
            n_exist += 1
        a, _ = fcoef(M)
        if all(int(a.dot(cv)) % 5 == 0 for cv in cols) and int(a.dot(u)) % 5 != 0:
            good_given.append((A, int(a.dot(u)) % 5))
    out.append(f"M={M} mod 5: elements of order 5 with integral translation on the coset: {n5}; "
               f"admitting some affine f with f.g=f+1: {n_exist}; with the Remark's f: {len(good_given)}")
    if good_given:
        A, const = good_given[0]
        e = pow(const, -1, 5)  # g^e satisfies f.g^e = f+1
        Ae = I8
        for _ in range(e):
            Ae = Ae.dot(A)
        t = xs - Ae.dot(xs)
        out.append(f"  g = x -> A x + t with f.g = f+1 (g = power {e} of a found element):")
        out.append("  A = " + str([[str(v) for v in row] for row in Ae]))
        out.append("  t = " + str([str(v) for v in t]))
        # brute-force check on actual pairs of cores, all totals <= MMAX with total = M mod 5
        allpairs = 0
        bad = 0
        for s in range(M % 5, MMAX + 1, 5):
            pts = set()
            for tt in range(s + 1):
                for c in cores[tt]:
                    for d in cores[s - tt]:
                        pts.add(tuple(c[1:]) + tuple(d[1:]))
            for p_ in pts:
                x = np.array([Fr(v) for v in p_], dtype=object)
                gx = Ae.dot(x) + t
                img = tuple(int(v) for v in gx) if all(v.denominator == 1 for v in gx) else None
                y = x
                for _ in range(5):
                    y = Ae.dot(y) + t
                if img not in pts or fx(M, gx) != (fx(M, x) + 1) % 5 or key(y.reshape(1, 8)) != key(x.reshape(1, 8)):
                    bad += 1
            allpairs += len(pts)
        out.append(f"  checked on {allpairs} actual core pairs (totals <= {MMAX}, = M mod 5): g maps total to total, "
                   f"g^5 = id, f.g = f+1; failures {bad}")

open(__file__.replace(".py", ".out"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
