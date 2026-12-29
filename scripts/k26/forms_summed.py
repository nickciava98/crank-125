"""Row 10, shape sublanguage, summed semantics with CASE on [omega = 0] (the shape of the Andrews-Garvan crank):
F(lam) = U_f . A(lam) in (Z/5)^k, U_0, U_1 : F_5^4 -> F_5^k, f = [omega = 0].  F is equidistributed iff for every
nonzero xi in F_5^k: T0^(U_0^T xi) + T1^(U_1^T xi) = 0 (T_f^ the Fourier transform of the law of A on the flag f).
So the image W = {(U_0^T xi, U_1^T xi)} is a k-dim subspace of F_5^8 with W \\ 0 inside the set
Z = {(a, b) : T0^(a) + T1^(b) = 0}; injectivity of xi -> (.,.) is needed (k-dim).  Zero search = subsp on the
indicator of Z (as Fourier zeros of nothing: we pass Z directly), exact recheck of every subspace found.
Usage: forms_summed.py k n [n ...]"""
import sys, itertools
import numpy as np
from collections import Counter
t = 5; k = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
def law(n):
    H = np.fromfile(f'forms_{n}.bin', dtype=np.uint32).reshape(5, 5, 125, 5)
    T = np.zeros((2, 5, 5, 5, 5), dtype=np.int64)
    for l1, l, om, cr in zip(*np.nonzero(H)):
        f = 1 if om == 0 else 0
        T[f, l1, l, om % 5, (l if om == 0 else (cr + om)) % 5] += int(H[l1, l, om, cr])
    return T
pts = np.array(list(itertools.product(range(5), repeat=4)))
def zero_set(T):
    F0 = np.fft.fftn(T[0].astype(float)).reshape(-1); F1 = np.fft.fftn(T[1].astype(float)).reshape(-1)
    S = F0[:, None] + F1[None, :]
    return np.abs(S) < 1e-7 * T.sum()                      # (625, 625) boolean: a index, b index
def idx(v): return int(v[0]) * 125 + int(v[1]) * 25 + int(v[2]) * 5 + int(v[3])
def exact(T, U0, U1):
    c = Counter()
    for f, U in ((0, U0), (1, U1)):
        for a in zip(*np.nonzero(T[f])):
            c[tuple(np.array(U) @ np.array(a) % 5)] += int(T[f][a])
    return len(c) == 5 ** k and len(set(c.values())) == 1
Zs = {n: zero_set(law(n)) for n in ns}; Ts = {n: law(n) for n in ns}
Z = np.logical_and.reduce([Zs[n] for n in ns])
cand = np.argwhere(Z)                                       # pairs (a, b), excluding (0, 0)
cand = [tuple(int(x) for x in pts[i]) + tuple(int(x) for x in pts[j]) for i, j in cand if i or j]
print(f"n = {ns}: {len(cand)} nonzero vectors (a, b) in Z", flush=True)
Zset = set(cand)
def norm(v):
    f = next(x for x in v if x); inv = pow(f, -1, 5); return tuple(x * inv % 5 for x in v)
lines = sorted({norm(v) for v in Zset if all(tuple(c * x % 5 for x in v) in Zset for c in range(1, 5))})
print(f"  projective lines in Z: {len(lines)}", flush=True)
subs = [[l] for l in lines]
for dim in range(2, k + 1):
    new = set()
    for B in subs:
        for l in lines:
            if l <= B[-1]: continue
            span_ok = all(tuple(sum(c * b[i] for c, b in zip(co, B + [l])) % 5 for i in range(8)) in Zset
                          for co in itertools.product(range(5), repeat=dim) if any(co))
            if span_ok: new.add(tuple(B + [l]))
    subs = [list(s) for s in new]
    print(f"  {dim}-dim subspaces (with a sorted basis of lines): {len(subs)}", flush=True)
good = 0
for B in subs:
    M = np.array(B)                                         # rows = images of the basis xi_i: (a_i, b_i)
    U0, U1 = M[:, :4], M[:, 4:]                             # U_f^T xi = sum xi_i row_i  =>  U_f = rows
    if all(exact(Ts[n], U0, U1) for n in ns):
        good += 1
        if good <= 5: print("   exact:", U0.tolist(), U1.tolist())
print(f"exact solutions (bases, with repetitions): {good}")
