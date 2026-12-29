import sys
import numpy as np

M = int(sys.argv[1]) if len(sys.argv) > 1 else 300
KMAX = 5 * M + 4

# box bound: 8(|k|+1) = U^2+A^2+B^2+5v^2 ; c recovered from (U,A,B,v):
# c1+c2+c3+c4 = (U-2)/5, and |ci| <= sum of |inverse row| * bounds; use generous box + boundary check
R = int(np.ceil(np.sqrt(2 * KMAX / 5.0))) + 6
rng = np.arange(-R, R + 1, dtype=np.int64)

N = {r: {v: [0] * (M + 1) for v in range(5)} for r in range(5)}
maxabs = 0
c1, c2, c3 = np.meshgrid(rng, rng, rng, indexing="ij")
c1 = c1.ravel(); c2 = c2.ravel(); c3 = c3.ravel()
for c4v in rng:
    c4 = np.full_like(c1, c4v)
    c0 = -(c1 + c2 + c3 + c4)
    s2 = c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4
    assert np.all(s2 % 2 == 0)
    k = 5 * s2 // 2 + c1 + 2 * c2 + 3 * c3 + 4 * c4
    Q = c1 + 4 * c2 + 9 * c3 + 16 * c4
    assert np.all(k >= 0)
    sel = k <= KMAX
    if not sel.any():
        continue
    ks = k[sel]; Qs = Q[sel] % 5
    m = np.max(np.abs(np.stack([c0[sel], c1[sel], c2[sel], c3[sel], c4[sel]])))
    maxabs = max(maxabs, int(m))
    idx = (ks % 5) * 5 * (M + 1) + Qs * (M + 1) + ks // 5
    cnt = np.bincount(idx, minlength=25 * (M + 1))
    for r in range(5):
        for v in range(5):
            base = r * 5 * (M + 1) + v * (M + 1)
            arr = N[r][v]
            seg = cnt[base:base + M + 1]
            for i in np.nonzero(seg)[0]:
                arr[i] += int(seg[i])
assert maxabs < R - 1, (maxabs, R)


def mul_1mxn(a, n, e=1):
    # a *= (1 - x^n)^e  (e may be negative -> division), truncated, exact ints
    if e > 0:
        for _ in range(e):
            for i in range(len(a) - 1, n - 1, -1):
                a[i] -= a[i - n]
    else:
        for _ in range(-e):
            for i in range(n, len(a)):
                a[i] += a[i - n]
    return a


def prod(r, kind):
    a = [0] * (M + 1); a[0] = 1
    for n in range(1, M + 1):
        if n % 5 == 0:
            mul_1mxn(a, n, 3)  # E(x^5)^3
        if n % 25 == 0:
            mul_1mxn(a, n, 1)  # E(x^25)
        if n % 5 in (1, 4):
            mul_1mxn(a, n, r)  # 1/G^r
        if n % 5 in (2, 3):
            mul_1mxn(a, n, 3 - r)  # 1/H^(3-r)
        if n % 5 == 0 and (n // 5) % 5 in (2, 3) and kind == "H":
            mul_1mxn(a, n, 1)  # 1/H(x^5)
        if n % 5 == 0 and (n // 5) % 5 in (1, 4) and kind == "G":
            mul_1mxn(a, n, 1)  # 1/G(x^5)
    if kind == "G":
        a = [0] + a[:-1]
    return a


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def neg(a):
    return [-x for x in a]


out = []
allok = True
for r in range(4):
    v0 = (4 * r) % 5
    Nr = N[r]
    n_ = lambda j: Nr[(v0 + j) % 5]
    PH = prod(r, "H"); PG = prod(r, "G")
    if r in (0, 1):
        ids = [("N_v0-N_v0+2 = P_H", sub(n_(0), n_(2)), PH), ("N_v0+1-N_v0+2 = P_G", sub(n_(1), n_(2)), PG)]
        negs = [("N_v0-N_v0+1", sub(n_(0), n_(1)))]
    elif r == 2:
        ids = [("N_v0+1-N_v0+2 = -P_H", sub(n_(1), n_(2)), neg(PH)), ("N_v0-N_v0+1 = -P_G", sub(n_(0), n_(1)), neg(PG))]
        negs = [("N_v0-N_v0+2", sub(n_(0), n_(2)))]
    else:
        ids = [("N_v0+1-N_v0+2 = P_H", sub(n_(1), n_(2)), PH), ("N_v0-N_v0+1 = P_G", sub(n_(0), n_(1)), PG)]
        negs = [("N_v0-N_v0+2", sub(n_(0), n_(2)))]
    for name, L, Rr in ids:
        bad = [i for i in range(M + 1) if L[i] != Rr[i]]
        ok = not bad
        allok &= ok
        out.append(f"r={r} {name}: {'PASS' if ok else 'FAIL first mismatch at ' + str(bad[:5])} (coeff x^0..x^{M}); primi coeff {L[:8]} ; max|coef|={max(map(abs, L))}")
    for name, L in negs:
        for tgt, T in (("P_H", PH), ("-P_H", neg(PH)), ("P_G", PG), ("-P_G", neg(PG))):
            bad = [i for i in range(M + 1) if L[i] != T[i]]
            out.append(f"  neg r={r} {name} vs {tgt}: {'DIVERSO (atteso) prima diff x^' + str(bad[0]) if bad else 'UGUALE (!!)'}")
            if not bad:
                allok = False
# r=4 sanity: what do the differences look like (not part of theorem)
out.append(f"maxabs c = {maxabs}, box R={R}, M={M}")
out.append("TUTTO PASS" if allok else "QUALCOSA FALLISCE")
print("\n".join(out))
