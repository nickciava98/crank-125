import time
import numpy as np

T0 = time.time()
OUT = []


def log(s=""):
    print(s, flush=True)
    OUT.append(s)


# Z[w] element: int vector of length 5 (coeffs of 1,w,..,w^4), modulo (1,1,1,1,1).
# Series with Z[w] coefficients: int64 array shape (5, N).

def zw(*pairs):
    v = np.zeros(5, dtype=np.int64)
    for e, c in pairs:
        v[e % 5] += c
    return v


def wpow(e):
    return zw((e, 1))


def zmul(a, b):
    out = np.zeros(5, dtype=np.int64)
    for i in range(5):
        for j in range(5):
            out[(i + j) % 5] += a[i] * b[j]
    return out


def norm(v):
    # reduce to basis 1,w,w^2,w^3 (component 4 becomes 0)
    v = np.asarray(v)
    return v - v[4] if v.ndim == 1 else v - v[4:5]


def basis(v):
    return tuple(int(x) for x in norm(v)[:4])


def embed(intser):
    s = np.zeros((5, len(intser)), dtype=np.int64)
    s[0] = intser
    return s


def smul(a, b, N):
    out = np.zeros((5, N), dtype=np.int64)
    for i in range(5):
        if not a[i].any():
            continue
        for j in range(5):
            if not b[j].any():
                continue
            out[(i + j) % 5] += np.convolve(a[i, :N], b[j, :N])[:N]
    return out


def scal(c, a):
    out = np.zeros_like(a)
    for i in range(5):
        for j in range(5):
            out[(i + j) % 5] += c[i] * a[j]
    return out


def guard(*arrs):
    for a in arrs:
        assert np.abs(a).max() < 2 ** 55, "overflow risk"


def mismatches(a, b):
    d = norm(a - b)
    return int(np.count_nonzero(d.any(axis=0)))


# integer series
def imul(a, b, N):
    return np.convolve(a[:N], b[:N])[:N]


def euler(N, step=1):
    s = np.zeros(N, dtype=np.int64)
    s[0] = 1
    n = step
    while n < N:
        s[n:] -= s[:N - n].copy()
        n += step
    return s


def prod_one_minus(N, cond, sign):
    # sign=+1: prod (1-x^n); sign=-1: prod (1-x^n)^{-1}, over n>=1 with cond(n)
    s = np.zeros(N, dtype=np.int64)
    s[0] = 1
    for n in range(1, N):
        if not cond(n):
            continue
        if sign > 0:
            s[n:] = s[n:] - s[:N - n]
        else:
            for m in range(n, N):
                s[m] += s[m - n]
    return s


def dilate(s, k, N):
    out = np.zeros(N, dtype=s.dtype)
    idx = np.arange(len(s)) * k
    ok = idx < N
    out[idx[ok]] = s[ok]
    return out


def dilate5(S, k, N):
    out = np.zeros((5, N), dtype=np.int64)
    for i in range(5):
        out[i] = dilate(S[i], k, N)
    return out


# ---------- A_alpha via 5-cores ----------
def cores(N):
    Bd = int(np.sqrt(2 * N / 5)) + 6
    r = np.arange(-Bd, Bd + 1)
    c0, c1, c2, c3 = np.meshgrid(r, r, r, r, indexing="ij")
    c0, c1, c2, c3 = c0.ravel(), c1.ravel(), c2.ravel(), c3.ravel()
    c4 = -(c0 + c1 + c2 + c3)
    sq = c0 ** 2 + c1 ** 2 + c2 ** 2 + c3 ** 2 + c4 ** 2
    size = (5 * sq) // 2 + (c1 + 2 * c2 + 3 * c3 + 4 * c4)
    Q = (c1 + 4 * c2 + 9 * c3 + 16 * c4) % 5
    keep = size < N
    # sanity: bound large enough (max |c_i| among kept strictly inside box)
    m = np.max(np.abs(np.stack([c0, c1, c2, c3, c4])[:, keep]))
    assert m < Bd - 1
    return size[keep], Q[keep]


def A_series(alpha, N, sizes, Q):
    A = np.zeros((5, N), dtype=np.int64)
    np.add.at(A, ((alpha * Q) % 5, sizes), 1)
    return A


# ---------- B_j ----------
def psi(j, k):
    k %= 5
    if k == 1:
        return wpow(0)
    if k == 4:
        return -wpow(0)
    if k == 2:
        return zw((0, 1), (2 * j, 1), (3 * j, 1))
    if k == 3:
        return zw((j, 1), (4 * j, 1))
    raise ValueError


def B_series(j, N):
    B = np.zeros((5, N), dtype=np.int64)
    ps = {k: psi(j, k) for k in range(1, 5)}
    for k in range(1, N):
        if k % 5 == 0:
            continue
        for t in range(k, N, k):
            if t % 5:
                B[:, t] += ps[k % 5]
    return B


def crank_F(alpha, N):
    # F(z,x) = (x;x) / ((zx;x)(z^-1 x;x)), z = w^alpha
    s = embed(euler(N))
    for e in (alpha, -alpha):
        for n in range(1, N):
            # multiply by 1/(1 - z^e x^n): s[m] += z^e s[m-n], increasing m
            for m in range(n, N):
                s[:, m] += np.roll(s[:, m - n], e % 5)
    return s


# ================== setup ==================
NQ = 1005             # q-precision for A, B, V (q^0..q^1004)
NX = NQ // 5 + 1      # x-precision (x = q^5) : 0..201
log("Independent verification k80 -- exact arithmetic in Z[w] (int64 vectors mod (1,1,1,1,1), overflow-guarded)")
log(f"q-precision q^0..q^{NQ - 1}, x=q^5 precision x^0..x^{NX - 1}")

sizes, Qv = cores(NQ)
log(f"5-cores with size < {NQ}: {len(sizes)}  (t={time.time() - T0:.1f}s)")
A = {a: A_series(a, NQ, sizes, Qv) for a in range(5)}

E_q = euler(NQ)
results = {}

# ---------- (1) ----------
N1 = 301
E5_5 = embed(dilate(imul(imul(imul(imul(euler(N1), euler(N1), N1), euler(N1), N1), euler(N1), N1), euler(N1), N1), 5, N1))
lhs = smul(A[0][:, :N1], embed(E_q[:N1]), N1)
mm = mismatches(lhs, E5_5)
# also direct: A_0 = E(q^5)^5 / E(q), with 1/E via exact python ints
log("")
log("(1) A_0 * E(q) == E(q^5)^5 (equivalent to A_0 = E(q^5)^5/E(q)), coefficients q^0..q^300")
inv = [0] * N1
inv[0] = 1
Ei = [int(x) for x in E_q[:N1]]
for n in range(1, N1):
    inv[n] = -sum(Ei[k] * inv[n - k] for k in range(1, n + 1) if Ei[k])
e5 = [int(x) for x in E5_5[0]]
rat = [sum(e5[k] * inv[n - k] for k in range(n + 1)) for n in range(N1)]
a0 = [int(x) for x in norm(A[0])[0, :N1]]
mm2 = sum(1 for n in range(N1) if rat[n] != a0[n] or norm(A[0])[1:, n].any())
log(f"    mismatches (product form): {mm};  mismatches (direct series division, python ints): {mm2}")
results[1] = mm == 0 and mm2 == 0

# ---------- integer series in x ----------
Gx = prod_one_minus(NX, lambda n: n % 5 in (1, 4), -1)
Hx = prod_one_minus(NX, lambda n: n % 5 in (2, 3), -1)
Ginv = prod_one_minus(NX, lambda n: n % 5 in (1, 4), +1)
Hinv = prod_one_minus(NX, lambda n: n % 5 in (2, 3), +1)
Ex = euler(NX)
Ex5 = dilate(Ex, 5, NX)
Ex5_2 = imul(Ex5, Ex5, NX)
Ex5_3 = imul(Ex5_2, Ex5, NX)
Ex5_5 = imul(Ex5_3, Ex5_2, NX)
assert np.array_equal(imul(Gx, Ginv, NX)[:NX], np.eye(1, NX, 0, dtype=np.int64)[0])

# ---------- (2) Lemma K ----------
log("")
log("(2) Lemma K: B_j = E(q^25)^2 [psi1 q G^2/H + (psi1+psi2) q^2 G + (psi1-psi2) q^3 H + psi2 q^4 H^2/G], G,H at q^5")
Bser = {}
Bcomp = {}
ok2 = True
for j in range(1, 5):
    Bj = B_series(j, NQ)
    Bser[j] = Bj
    p1, p2 = psi(j, 1), psi(j, 2)
    comps = {
        1: scal(p1, embed(imul(Ex5_2, imul(imul(Gx, Gx, NX), Hinv, NX), NX))),
        2: scal(p1 + p2, embed(imul(Ex5_2, Gx, NX))),
        3: scal(p1 - p2, embed(imul(Ex5_2, Hx, NX))),
        4: scal(p2, embed(imul(Ex5_2, imul(imul(Hx, Hx, NX), Ginv, NX), NX))),
    }
    Bcomp[j] = comps
    rhs = np.zeros((5, NQ), dtype=np.int64)
    for s, C in comps.items():
        D = dilate5(C, 5, NQ + 5)
        rhs[:, s:] += D[:, :NQ - s]
    guard(Bj, rhs)
    m = mismatches(Bj, rhs)
    ok2 &= m == 0
    log(f"    j={j}: psi1={basis(p1)} psi2={basis(p2)}  coefficients q^0..q^{NQ - 1}: mismatches {m}")
results[2] = ok2

# ---------- (3) Lemma A ----------
log("")
log("(3) Lemma A: A_alpha = sum_r q^r A_r(q^5), A_4=0, A_r = c_r E(x^5)^3 G^{1-r} H^{r-2} F(w^alpha,x)")
Fz = {}
Acomp = {}
ok3 = True
ctrl_mm = {}


def GH(r):
    out = np.eye(1, NX, 0, dtype=np.int64)[0]
    pg, ph = 1 - r, r - 2
    for _ in range(abs(pg)):
        out = imul(out, Gx if pg > 0 else Ginv, NX)
    for _ in range(abs(ph)):
        out = imul(out, Hx if ph > 0 else Hinv, NX)
    return out


GHr = {r: GH(r) for r in range(4)}
for a in range(1, 5):
    Fz[a] = crank_F(a, NX)
    c = {0: wpow(0), 1: wpow(-a), 2: zw((0, 1), (a, 1)), 3: -zw((0, 1), (-a, 1))}
    Ar = {r: A[a][:, r::5][:, :NX] for r in range(5)}
    nx_avail = min(Ar[r].shape[1] for r in range(5))
    m4 = int(np.count_nonzero(norm(Ar[4][:, :nx_avail]).any(axis=0)))
    line = f"    alpha={a}: A_4 nonzero coeffs (x^0..x^{nx_avail - 1}): {m4};"
    ok3 &= m4 == 0
    Acomp[a] = {}
    for r in range(4):
        base = smul(embed(imul(Ex5_3, GHr[r], NX)), Fz[a], NX)
        pred = scal(c[r], base)
        Acomp[a][r] = pred
        guard(pred)
        m = mismatches(Ar[r][:, :nx_avail], pred[:, :nx_avail])
        ok3 &= m == 0
        line += f" r={r}: {m}"
        if r == 2:
            bad = scal(zw((0, 1), (2 * a, 1)), base)
            ctrl_mm[a] = mismatches(Ar[r][:, :nx_avail], bad[:, :nx_avail])
    log(line + f"  (range x^0..x^{nx_avail - 1})")
results[3] = ok3
log("    NEGATIVE CONTROL (c_2 -> 1+w^{2 alpha}): mismatches in A_2 per alpha: "
    + ", ".join(f"alpha={a}: {ctrl_mm[a]}/{nx_avail}" for a in range(1, 5)))
ctrl_ok = all(v > 0 for v in ctrl_mm.values())

# ---------- V, (4), (5), (6) ----------
log("")
log("(4) V/E = E(q^5)^5 (W0 G(q^5) + W1 q H(q^5)); check up to q^200")
NV = 201
Gq5 = dilate(Gx, 5, NV)
Hq5 = dilate(Hx, 5, NV)
E5q5 = dilate(Ex5_5, 1, NV)  # placeholder (overwritten below)
E5q5 = dilate(imul(imul(imul(imul(Ex, Ex, NX), Ex, NX), Ex, NX), Ex, NX), 5, NV)
Eint = [int(x) for x in E_q[:NV]]
ok4 = True
ok5 = True
ok6 = True
W = {}
for a in range(1, 5):
    for j in range(1, 5):
        AB = smul(A[a], Bser[j], NQ)
        guard(AB)
        V = AB[:, 4::5][:, :NV]
        assert V.shape[1] == NV
        # exact series division V/E with python ints
        Vi = [[int(x) for x in V[i]] for i in range(5)]
        D = [[0] * NV for _ in range(5)]
        for i in range(5):
            for n in range(NV):
                D[i][n] = Vi[i][n] - sum(Eint[k] * D[i][n - k] for k in range(1, n + 1) if Eint[k])
        Dn = norm(np.array(D, dtype=object))
        W0 = np.array(Dn[:, 0], dtype=np.int64)
        W1 = np.array(Dn[:, 1], dtype=np.int64)
        W[(a, j)] = (W0, W1)
        pred = scal(W0, embed(imul(E5q5, Gq5, NV)))
        pred[:, 1:] += scal(W1, embed(imul(E5q5, Hq5, NV)))[:, :NV - 1]
        m = sum(1 for n in range(NV) if any(int(Dn[i, n]) != int(norm(pred)[i, n]) for i in range(5)))
        # same check in product form: V == E * pred
        m_b = mismatches(V, smul(embed(E_q[:NV]), pred, NV))
        ok4 &= m == 0 and m_b == 0
        # (6): coefficients K = 2,3,4 mod 5
        nz6 = sum(1 for n in range(NV) if n % 5 in (2, 3, 4) and any(Dn[i, n] != 0 for i in range(5)))
        ok6 &= nz6 == 0
        # (5): V(x) = A0 B4 + A1 B3 + A2 B2 + A3 B1 (in x), from closed forms
        Vx = np.zeros((5, NX), dtype=np.int64)
        for r, s in ((0, 4), (1, 3), (2, 2), (3, 1)):
            Vx += smul(Acomp[a][r], Bcomp[j][s], NX)
        m5 = mismatches(V, Vx[:, :NV])
        # K constant
        c = {0: wpow(0), 1: wpow(-a), 2: zw((0, 1), (a, 1)), 3: -zw((0, 1), (-a, 1))}
        p1, p2 = psi(j, 1), psi(j, 2)
        K = zmul(c[0], p2) + zmul(c[1], p1 - p2) + zmul(c[2], p1 + p2) + zmul(c[3], p1)
        m5b = mismatches(V, scal(K, smul(embed(Ex5_5), Fz[a], NX))[:, :NV])
        W0p = K
        W1p = zmul(K, zw((a, 1), (-a, 1)))
        wmatch = basis(W0p) == basis(W0) and basis(W1p) == basis(W1)
        ok5 &= m5 == 0 and m5b == 0 and wmatch
        log(f"    (a={a},j={j}) W0={basis(W0)} W1={basis(W1)} | (4) mism q^0..q^200: {m}/{m_b}"
            f" | (5) V vs sum A_rB_s: {m5}, V vs K E(x^5)^5 F: {m5b}, K={basis(K)}, W from algebra match: {wmatch}"
            f" | (6) nonzero at K=2,3,4 mod 5: {nz6}")
results[4] = ok4
results[5] = ok5
results[6] = ok6

# dependence structure
log("")
log("Dependence of (W0,W1) on (alpha,j):")
for a in range(1, 5):
    ref = W[(a, 1)]
    rel = []
    for j in range(1, 5):
        w0, w1 = W[(a, j)]
        if basis(w0) == basis(ref[0]) and basis(w1) == basis(ref[1]):
            rel.append(f"j={j}:+")
        elif basis(w0) == basis(-ref[0]) and basis(w1) == basis(-ref[1]):
            rel.append(f"j={j}:-")
        else:
            rel.append(f"j={j}:other")
    log(f"    alpha={a}: relative to j=1 -> " + ", ".join(rel))

# F/E 5-dissection consequence (independent of A,B): F(z,q)/E(q) = G(q^5) + (z+z^-1) q H(q^5)
log("")
log("Implied identity: F(w^a,q)/(q;q) = 1/((zq;q)(z^-1q;q)) = G(q^5) + (z+z^-1) q H(q^5); checked to q^200:")
for a in range(1, 5):
    Fq = crank_F(a, NV)
    Fi = [[int(x) for x in Fq[i]] for i in range(5)]
    D = [[0] * NV for _ in range(5)]
    for i in range(5):
        for n in range(NV):
            D[i][n] = Fi[i][n] - sum(Eint[k] * D[i][n - k] for k in range(1, n + 1) if Eint[k])
    Dn = norm(np.array(D, dtype=object))
    pred = embed(Gq5.copy())
    pred[:, 1:] += scal(zw((a, 1), (-a, 1)), embed(Hq5))[:, :NV - 1]
    pn = norm(pred)
    m = sum(1 for n in range(NV) if any(int(Dn[i, n]) != int(pn[i, n]) for i in range(5)))
    log(f"    alpha={a}: mismatches {m}")

log("")
log(f"Negative control produced mismatches for every alpha: {ctrl_ok}")
log(f"Total time: {time.time() - T0:.1f}s")
log("")
for k in range(1, 7):
    log(f"CLAIM ({k}): {'PASS' if results[k] else 'FAIL'}")
log(f"NEGATIVE CONTROL: {'OK (detected)' if ctrl_ok else 'NOT DETECTED'}")

with open(__file__.rsplit("/", 1)[0] + "/raw_output.txt", "w") as f:
    f.write("\n".join(OUT) + "\n")
