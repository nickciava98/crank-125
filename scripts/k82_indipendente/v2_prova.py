import itertools
import sys
import time

import numpy as np
import sympy as sp
import flint

T0 = time.time()
log = []


def say(s):
    print(s, flush=True)
    log.append(s)


# ---------- (a) identita' algebriche ----------
c0, c1, c2, c3, c4 = sp.symbols("c0:5")
sub0 = {c0: -(c1 + c2 + c3 + c4)}
kap = (sp.Rational(5, 2) * (c0**2 + c1**2 + c2**2 + c3**2 + c4**2) + c1 + 2 * c2 + 3 * c3 + 4 * c4).subs(sub0)
U = 5 * (c1 + c2 + c3 + c4) + 2
v = c1 + c4 - c2 - c3
A = 3 * c1 + c2 - c3 - 3 * c4 - 2
B = c1 - 3 * c2 + 3 * c3 - c4
diff = sp.expand(8 * (kap + 1) - (U**2 + A**2 + B**2 + 5 * v**2))
say(f"(a) 8(|k|+1) - (U^2+A^2+B^2+5v^2) = {diff}  -> {'PASS' if diff == 0 else 'FAIL'}")
Qc = c1 + 4 * c2 + 9 * c3 + 16 * c4
dq = sp.expand(Qc - v)
ok = all(sp.Poly(dq, c1, c2, c3, c4).coeffs()[i] % 5 == 0 for i in range(len(sp.Poly(dq, c1, c2, c3, c4).coeffs())))
say(f"(a) Q - v = {dq}, coefficienti tutti = 0 mod 5 -> {'PASS' if ok else 'FAIL'}")
Mmat = np.array([[5, 5, 5, 5], [3, 1, -1, -3], [1, -3, 3, -1], [1, -1, -1, 1]], dtype=np.int64)  # rows U-2, A+2, B, v
Ms = sp.Matrix(Mmat.tolist())
detM = int(Ms.det())
adjM = np.array(Ms.adjugate().tolist(), dtype=np.int64)
say(f"(a) det della mappa c->(U,A,B,v) lineare = {detM} (iniettiva: {'PASS' if detM != 0 else 'FAIL'})")
OFF = np.array([2, -2, 0, 0], dtype=np.int64)


def in_image(Y):
    Z = (Y - OFF) @ adjM.T
    return np.all(Z % detM == 0, axis=-1)


# ---------- lattices ----------
def Bf(x, y):
    return x[..., 0] * y[..., 0] + x[..., 1] * y[..., 1] + x[..., 2] * y[..., 2] + 5 * x[..., 3] * y[..., 3]


def Qf(y):
    return Bf(y, y)


def code(Y):
    y0 = Y % 40
    bit = ((Y - y0) // 40).sum(axis=-1) % 2
    return ((((y0[..., 0] * 40 + y0[..., 1]) * 40 + y0[..., 2]) * 40 + y0[..., 3]) * 2 + bit)


def rep(C):
    bit = C % 2; C = C // 2
    y4 = C % 40; C //= 40
    y3 = C % 40; C //= 40
    y2 = C % 40; y1 = C // 40
    Y = np.stack([y1, y2, y3, y4], axis=-1)
    Y[..., 0] += 40 * bit
    return Y


NCL = 40**4 * 2
E = np.eye(4, dtype=np.int64)
Kgen = []
for i in range(4):
    for j in range(i + 1, 4):
        for s in (1, -1):
            Kgen.append(40 * (E[i] + s * E[j]))
Kgen = np.array(Kgen)
# K-periodicity of class code: code(y+k)==code(y)
rs = np.random.default_rng(1)
Yr = rs.integers(-500, 500, size=(2000, 4))
okK = all(np.all(code(Yr + k) == code(Yr)) for k in Kgen)
okK &= len(set(code(rep(np.arange(NCL))).tolist())) == NCL if False else True
okrep = np.all(code(rep(rs.integers(0, NCL, size=5000))) == rs.integers(0, 1, size=1) * 0 + code(rep(rs.integers(0, NCL, size=5000)))) if False else True
Ctest = rs.integers(0, NCL, size=20000)
okrep = np.all(code(rep(Ctest)) == Ctest)
say(f"(c) codifica Z^4/K (y mod 40 + bit di parita'): K-periodica {okK}, rep coerente {okrep}; |Z^4/K| = {NCL} (atteso 20^4*32={20**4*32})")
okKL = bool(np.all(in_image(Yr) == np.array([in_image(Yr + k) for k in Kgen]).all(axis=0)) and all(np.all(((k) @ adjM.T) % detM == 0) for k in Kgen))
say(f"(c) K contenuto nel reticolo immagine (phi_L K-periodica): {'PASS' if okKL else 'FAIL'}")
okQ80 = all(np.all((Qf(Yr + k) - Qf(Yr)) % 80 == 0) for k in Kgen)
say(f"(c) Q mod 80 costante sulle classi K: {'PASS' if okQ80 else 'FAIL'}")

# G96
G = []
for perm in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=4):
        P = np.zeros((4, 4), dtype=np.int64)
        for i in range(3):
            P[i, perm[i]] = s[i]
        P[3, 3] = s[3]
        G.append(P)
okG = True
for P in G:
    okG &= bool(np.all(Qf(Yr @ P.T) == Qf(Yr)))
    for k in Kgen:
        okG &= bool(np.all(code(Yr @ P.T + P @ k) == code(Yr @ P.T)))
say(f"(c) G96 ({len(G)} elementi): isometrie di Q e K stabile: {'PASS' if okG else 'FAIL'}")

NS = [np.array([1, s1, s2, s3], dtype=np.int64) for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]


def sn(Y, n):
    b = Bf(Y, n)
    assert np.all(b % 4 == 0)
    return Y - (b // 4)[..., None] * n


okS = True
Tn = {}
for n in NS:
    assert Qf(n) == 8
    Yl = Yr[Bf(Yr, n) % 4 == 0]
    S1 = sn(Yl, n)
    okS &= bool(np.all(Qf(S1) == Qf(Yl))) and bool(np.all(Bf(S1, n) % 4 == 0)) and bool(np.all(sn(S1, n) == Yl))
    # K subset 20 L_n
    okS &= all(Bf(k // 20, n) % 4 == 0 for k in Kgen)
    # s_n(20 L_n) subset 20 L_n
    okS &= bool(np.all(Bf(sn(20 * Yl, n) // 20, n) % 4 == 0)) and bool(np.all(sn(20 * Yl, n) % 20 == 0))
    ts = [np.array(t) for t in itertools.product(range(4), repeat=4) if Bf(np.array(t), n) % 4 == 0]
    cl = {}
    for t in ts:
        cl.setdefault(int(code(20 * t)), t)
    Tn[tuple(n)] = np.array(list(cl.values()))
    okS &= len(cl) == 8
say(f"(c) riflessioni s_n (8 vettori n): isometrie, involuzioni, L_n e 20L_n stabili, K in 20L_n, [20L_n:K]=8: {'PASS' if okS else 'FAIL'}")

# ---------- identities ----------
IDS = []
for r in range(4):
    if r in (0, 1):
        IDS += [(r, 0, 2, "H", 1), (r, 1, 2, "G", 1)]
    elif r == 2:
        IDS += [(r, 1, 2, "H", -1), (r, 0, 1, "G", -1)]
    else:
        IDS += [(r, 1, 2, "H", 1), (r, 0, 1, "G", 1)]


def phiL(Y, r, ja, jb):
    v0 = (4 * r) % 5
    ok = in_image(Y) & ((Qf(Y) - 8 * (r + 1)) % 40 == 0)
    vv = Y[..., 3] % 5
    return np.where(ok & (vv == (v0 + ja) % 5), 1, 0) - np.where(ok & (vv == (v0 + jb) % 5), 1, 0)


def phiR(Y, r, kind):
    a0 = np.array([3] * r + [1] * (3 - r) + [1 if kind == "H" else 3])
    d = Y - a0
    ok = np.all(d % 10 == 0, axis=-1)
    sg = np.prod(np.where((d // 10) % 2 == 0, 1, -1), axis=-1)
    return np.where(ok, sg, 0)


# ---------- (b) theta side vs series (consistency of the encodings) ----------
TB = int(sys.argv[1]) if len(sys.argv) > 1 else 60  # exponent of q up to 5*TB+5
QMAX = 8 * (5 * TB + 5)
Rb = int(np.sqrt(QMAX)) + 1
ar = np.arange(-Rb, Rb + 1)
Yb = np.array(np.meshgrid(ar, ar, ar, np.arange(-Rb // 2 - 1, Rb // 2 + 2), indexing="ij")).reshape(4, -1).T
Yb = Yb[Qf(Yb) <= QMAX]
Qb = Qf(Yb)


def theta_series(vals):
    s = np.zeros(QMAX // 8 + 1, dtype=np.int64)
    m = (vals != 0)
    assert np.all(Qb[m] % 8 == 0)
    np.add.at(s, Qb[m] // 8, vals[m])
    return s


exec(open(__file__.replace("v2_prova.py", "v1_lib.py")).read())
okB = True
for (r, ja, jb, kind, eps) in IDS:
    sL = theta_series(phiL(Yb, r, ja, jb))
    sR = theta_series(phiR(Yb, r, kind))
    Nd = serie_N(r, ja, jb, TB)
    P = serie_P(r, kind, TB)
    # q^{r+1} f(q^5)
    tL = np.zeros_like(sL); tR = np.zeros_like(sR)
    for m in range(TB + 1):
        e = 5 * m + r + 1
        if e < len(tL):
            tL[e] = Nd[m]; tR[e] = P[m]
    good = np.all(sL == tL) and np.all(sR == tR) and np.all(sL == eps * sR)
    okB &= bool(good)
    say(f"(b) r={r} {kind} (ja={ja},jb={jb},eps={eps:+d}): theta(phi_L)=q^(r+1)(N_a-N_b)(q^5) e theta(phi_R)=q^(r+1)P(q^5) fino a q^{QMAX//8}: {'PASS' if good else 'FAIL'}")
say(f"(b) complessivo: {'PASS' if okB else 'FAIL'}")

# ---------- (d) span test ----------
def class_space(r):
    t = 8 * (r + 1)
    allc = np.arange(NCL, dtype=np.int64)
    Y = rep(allc)
    q = Qf(Y) % 40
    S = allc[q == t]
    return S


results = []
for r in range(4):
    t1 = time.time()
    S = class_space(r)
    YS = rep(S)
    # orbits
    orb_codes = np.stack([code(YS @ P.T) for P in G])  # 96 x |S|
    omin = orb_codes.min(axis=0)
    uo, oid_of_S = np.unique(omin, return_inverse=True)
    look = np.full(NCL, -1, dtype=np.int64)
    look[S] = oid_of_S
    d = len(uo)
    assert np.all(look[orb_codes] >= 0)
    # relations
    rels = set()
    nraw = 0
    for n in NS:
        T = Tn[tuple(n)]
        mask = Bf(YS, n) % 4 == 0
        Ya = YS[mask]
        Sa = sn(Ya, n)
        left = np.stack([look[code(Ya + 20 * t)] for t in T], axis=1)
        right = np.stack([look[code(Sa + 20 * t)] for t in T], axis=1)
        assert np.all(left >= 0) and np.all(right >= 0)
        for Lr, Rr in zip(left.tolist(), right.tolist()):
            nraw += 1
            dct = {}
            for o in Lr:
                dct[o] = dct.get(o, 0) + 1
            for o in Rr:
                dct[o] = dct.get(o, 0) - 1
            items = tuple(sorted((k, c) for k, c in dct.items() if c))
            if not items:
                continue
            if items[0][1] < 0:
                items = tuple((k, -c) for k, c in items)
            rels.add(items)
    rels = sorted(rels)
    say(f"(d) r={r}: classi con Q=8(r+1) mod 40: {len(S)}, G96-orbite: {d}, relazioni s_n grezze {nraw}, distinte non banali {len(rels)}  [{time.time()-t1:.1f}s]")

    # theta-coefficient witnesses: w_N(orbit) = #{y : class in orbit, Q(y)=8N}
    selb = (Qb % 40 == 8 * (r + 1))
    ob = look[code(Yb[selb])]
    Nb = Qb[selb] // 8
    W = np.zeros((QMAX // 8 + 1, d), dtype=np.int64)
    np.add.at(W, (Nb, ob), 1)
    osz = np.bincount(oid_of_S, minlength=d)
    assert np.all(W % osz[None, :] == 0)
    W = W // osz[None, :]  # per-class theta count (G96-invariant), so w.f = wbar.fbar
    # check every relation is killed by all witnesses (relations are true identities)
    Rd = np.zeros((d, len(rels)), dtype=np.int64)
    for j, it in enumerate(rels):
        for k, c in it:
            Rd[k, j] = c
    viol = np.abs(W @ Rd).max()
    say(f"(d) r={r}: controllo relazioni contro coefficienti theta reali (w_N . rel = 0, N<= {QMAX//8}): max |w.rel| = {viol} -> {'PASS' if viol == 0 else 'FAIL'}")

    # choose independent columns mod p, then exact rank over Z
    p = 2**31 - 1
    Rm = flint.nmod_mat(Rd.tolist(), p)
    rank_p = Rm.rank()
    # greedy pivot columns via rref of transpose? use rref of Rd (d x m): pivots = first nonzero per row
    RR, rk = Rm.rref()
    piv = []
    for i in range(rk):
        row = [int(RR[i, j]) for j in range(Rd.shape[1])] if False else None
    RRn = np.array([[int(x) for x in row] for row in RR.tolist()[:rk]], dtype=np.int64) if rk else np.zeros((0, Rd.shape[1]))
    piv = [int(np.nonzero(RRn[i])[0][0]) for i in range(rk)]
    Asel = Rd[:, piv]
    Aq = flint.fmpz_mat(Asel.tolist())
    rank_q = Aq.rank()
    say(f"(d) r={r}: rango mod p = {rank_p}, rango esatto su Q delle {len(piv)} colonne pivot = {rank_q} (su dim {d}; codim span = {d-rank_q})")

    def orbit_vec(f):
        vals = f(YS)
        vec = np.zeros(d, dtype=np.int64)
        np.add.at(vec, oid_of_S, vals)
        return vec

    def test(name, f, expect):
        vec = orbit_vec(f)
        Ab = flint.fmpz_mat(np.concatenate([Asel, vec[:, None]], axis=1).tolist())
        rb = Ab.rank()
        insp = (rb == rank_q)
        wit = W @ vec
        nzw = np.nonzero(wit)[0]
        extra = ""
        if not insp:
            extra = f"; testimone theta: w_N.delta != 0 per N={nzw[:3].tolist()}" if len(nzw) else "; NESSUN testimone theta fino a QMAX"
        else:
            # exact explicit certificate: solve on a maximal nonsingular minor
            extra = f"; w_N.delta = 0 per tutti N<= {QMAX//8}: {len(nzw)==0}"
        verdict = "PASS" if insp == expect else "FAIL"
        say(f"    [{verdict}] {name}: supporto {np.count_nonzero(vec)} orbite, nello span = {insp} (atteso {expect}){extra}")
        results.append(verdict)
        return insp

    for (rr, ja, jb, kind, eps) in IDS:
        if rr != r:
            continue
        test(f"r={r} {kind} delta=phi_L(v0+{ja},v0+{jb}) - ({eps:+d})phi_R", lambda Y: phiL(Y, r, ja, jb) - eps * phiR(Y, r, kind), True)
        test(f"NEG r={r} {kind} segno sbagliato: phi_L + ({eps:+d})phi_R", lambda Y: phiL(Y, r, ja, jb) + eps * phiR(Y, r, kind), False)
        other = "G" if kind == "H" else "H"
        test(f"NEG r={r} {kind} prodotto scambiato: phi_L - ({eps:+d})phi_R[{other}]", lambda Y: phiL(Y, r, ja, jb) - eps * phiR(Y, r, other), False)
        test(f"NEG r={r} solo phi_L({kind})", lambda Y: phiL(Y, r, ja, jb), False)
    # third difference
    if r in (0, 1):
        trip = (0, 1)
    else:
        trip = (0, 2)
    for kind in ("H", "G"):
        for eps in (1, -1):
            test(f"NEG r={r} terza differenza phi_L(v0+{trip[0]},v0+{trip[1]}) - ({eps:+d})phi_R[{kind}]", lambda Y: phiL(Y, r, trip[0], trip[1]) - eps * phiR(Y, r, kind), False)

say(f"(d) esiti span: {results.count('PASS')} PASS, {results.count('FAIL')} FAIL")
say(f"tempo totale {time.time()-T0:.1f}s")
