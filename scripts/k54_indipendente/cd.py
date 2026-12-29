import subprocess
from fractions import Fraction
import numpy as np
import sympy as sp

GP = "gp"

# A4 basis alpha_j = e_j - e_{j+1}, j=0..3, in Z^5; ell(c)=sum i c_i, ell(alpha_j) = -1
A = np.zeros((5, 4), dtype=int)
for j in range(4):
    A[j, j] = 1
    A[j + 1, j] = -1
ell = np.arange(5)
assert list(ell @ A) == [-1] * 4
p = np.array([Fraction(2 - i, 5) for i in range(5)], dtype=object)


def parse_mat(t):
    t = t.strip()[1:-1]
    return np.array([[int(v) for v in r.split(",")] for r in t.split(";")], dtype=int)


def lattice(nblocks, cond):
    # cond: rows of coefficients on (ell_0..ell_{nb-1}) mod 5; returns basis in Z^{5nb}
    n = 4 * nblocks
    C = []
    for row in cond:
        r = []
        for j in range(nblocks):
            r += [(-row[j]) % 5] * 4
        C.append(r)
    Cs = "[" + ";".join(",".join(map(str, r)) for r in C) + "]"
    script = f"""
C=Mat({Cs});K=lift(matkermod(C,5));K=mathnf(concat(K,5*matid({n})));
print(K);
"""
    out = subprocess.run([GP, "-q", "-f"], input=script, capture_output=True, text=True).stdout
    K = parse_mat(out.strip())
    BigA = np.zeros((5 * nblocks, n), dtype=int)
    for j in range(nblocks):
        BigA[5 * j:5 * j + 5, 4 * j:4 * j + 4] = A
    B = BigA @ K
    return B


def automorphisms(B):
    G = B.T @ B
    Gs = "[" + ";".join(",".join(map(str, r)) for r in G) + "]"
    script = f"G={Gs};a=qfauto(G);print(a[1]);for(i=1,#a[2],print(a[2][i]));\n"
    out = subprocess.run([GP, "-q", "-f"], input=script, capture_output=True, text=True).stdout.strip().split("\n")
    order = int(out[0])
    gens = []
    k = B.shape[1]
    for line in out[1:]:
        gens.append(parse_mat(line).astype(np.int64))
    for g in gens:
        assert (g.T @ G @ g == G).all()
    I = np.eye(k, dtype=np.int64)
    seen = {I.tobytes(): I}
    frontier = [I]
    while frontier:
        nf = []
        for m in frontier:
            for g in gens:
                h = g @ m
                key = h.tobytes()
                if key not in seen:
                    seen[key] = h
                    nf.append(h)
        frontier = nf
    elems = list(seen.values())
    assert len(elems) == order, (len(elems), order)
    return order, elems


def elem_order(m):
    k = m.shape[0]
    I = np.eye(k, dtype=np.int64)
    x = m
    for o in range(1, 1000):
        if (x == I).all():
            return o
        x = x @ m
    raise ValueError


def coords(B, v):
    Bs = sp.Matrix(B.tolist())
    vs = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v])
    y = (Bs.T * Bs).inv() * Bs.T * vs
    assert Bs * y == vs
    return y


def stabilizer(elems, y):
    D = int(sp.ilcm(*[sp.fraction(t)[1] for t in y]))
    yD = np.array([int(t * D) for t in y], dtype=np.int64)
    res = []
    for m in elems:
        w = m @ yD - yD
        if (w % D == 0).all():
            res.append(m)
    return res


out = []
# (C) single block
B1 = lattice(1, [[1]])
o1, E1 = automorphisms(B1)
out.append(f"(C) |Aut(L)| = {o1}")
ords1 = [elem_order(m) for m in E1]
for r in range(5):
    x = np.zeros(5, dtype=object)
    x[0], x[1] = -r, r
    assert sum(i * x[i] for i in range(5)) == r
    y = coords(B1, [Fraction(int(x[i])) - p[i] for i in range(5)])
    S = stabilizer(E1, y)
    so = sorted(elem_order(m) for m in S)
    out.append(f"  r={r}: #M={len(S)} orders={dict((o, so.count(o)) for o in set(so))}")
print("\n".join(out))

# (D) triples
B3 = lattice(3, [[1, 1, 1], [0, 1, 2]])
o3, E3 = automorphisms(B3)
out2 = [f"(D) |Aut(L3)| = {o3}, index in A4^3 = {round(abs(sp.Matrix((B3.T @ B3).tolist()).det() / 125) ** 0.5)}"]
ords3 = [elem_order(m) for m in E3]
out2.append(f"  element orders in Aut(L3): {dict((o, ords3.count(o)) for o in sorted(set(ords3)))}")
P3 = list(p) * 3
for a in range(5):
    for b in range(5):
        x = [0] * 15
        # block0 ell=a, block1 ell=b, block2 ell=0
        x[0], x[1] = -a, a
        x[5], x[6] = -b, b
        y = coords(B3, [Fraction(x[i]) - P3[i] for i in range(15)])
        S = stabilizer(E3, y)
        so = [elem_order(m) for m in S]
        out2.append(f"  class (l0+l1+l2, l1+2l2)=({(a + b) % 5},{b}): |Stab|={len(S)} order5={so.count(5)} orders={dict((o, so.count(o)) for o in sorted(set(so)))}")
print("\n".join(out2))
