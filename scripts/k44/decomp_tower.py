# k44 - Row 2: the decomposition TOWER at levels 25 and 125 (lifts Lemma D2 from level 5).
#
# Setup. A depth-2 Z/5^a-linear core/quotient statistic on lambda |- n is
#   s_theta(lambda) = A0.c(kappa) + sum_r Ar.c(kappa_r) + sum_r b_r|Q_r| + sum_rs B_rs|Q_rs|
# via the iterated 5-abacus: lambda -> (kappa, Q_0..Q_4), Q_r -> (kappa_r, Q_r0..Q_r4).
# The 25-core gamma of lambda is (kappa, kappa_0..kappa_4); the 25-quotient is (Q_rs).
#
# Claim (Lemma D25, level 25, zeta^25=1).  Using |Q_r| = |kappa_r| + 5*sum_s|Q_rs|,
#   sum_r b_r|Q_r| = sum_r b_r|kappa_r| + 5*sum_r b_r*(sum_s|Q_rs|),
# so mod 25 the statistic splits into a 25-CORE part (function of gamma) and a
# 25-QUOTIENT part (function of (Q_rs)), and the sum factorizes:
#   sum_{lambda|-n} zeta^{s_theta} = sum_j G25_j(A,b) * W25_j(B,b)
#   G25_j(A,b) = sum_{gamma 25-core, |gamma|=n-25j} zeta^{A0.c(kappa)+sum_r Ar.c(kappa_r)+sum_r b_r|kappa_r|}
#   W25_j(B,b) = [y^j] prod_{r,s} P(zeta^{B_rs + 5 b_r} y)        (the b-twist absorbs into B_rs -> B_rs+5b_r)
# At level 5 (zeta^5=1) the 5b_r term dies and W25 -> W5 = D2's W.  So D25 lifts D2; the b-twist is the new content.
#
# Claim (Lemma D125, level 125, zeta^125=1, for a DEPTH-2 statistic).  Iterating the size identity one level
# deeper (|Q_rs| = |kappa_rs| + 5*sum_t|Q_rst|) the character sum factorizes through the 125-CORE
# (the depth-3 core (kappa, kappa_r, kappa_rs)) and the depth-3 quotient:
#   sum_{lambda|-n} zeta^{s_theta} = sum_j G125_j(A,b,B) * W125_j(B,b)
# This verifier checks BOTH claims by EXACT comparison in Z[zeta_{5^a}] against direct enumeration of
# partitions of n (ground truth), at small n where enumeration is feasible.

import sys, random
from collections import defaultdict

# ---------- partitions and iterated 5-abacus (ground truth, from k36) ----------
def partitions(n):
    def gen(n, mx):
        if n == 0:
            yield (); return
        for k in range(min(n, mx), 0, -1):
            for rest in gen(n-k, k):
                yield (k,) + rest
    yield from gen(n, n)

def beta_set(lam, N):
    lam = list(lam) + [0]*(N-len(lam))
    return [lam[i] + (N-1-i) for i in range(N)]

def five_decomp(lam, N):
    B = beta_set(lam, N)
    runners = [[] for _ in range(5)]
    for b in B:
        runners[b % 5].append(b // 5)
    c = []; quo = []; base = N // 5
    for r in range(5):
        pos = sorted(runners[r]); nb = len(pos)
        c.append(nb - base)
        q = []
        for i in range(nb):
            val = pos[nb-1-i] - (nb-1-i)
            if val > 0: q.append(val)
        quo.append(tuple(q))
    assert sum(c) == 0, c
    sizes = [sum(q) for q in quo]
    return tuple(c), sizes, quo

def iterated3(lam, n):
    # depth-3 iterated 5-decomposition.
    L = len(lam); N = 5 * ((L + 10)//5 + 3)
    c0, sizeQ, quo = five_decomp(lam, N)           # depth 1: kappa + Q_r
    ckr = []; sizeQrs = []; quo_rs = []
    for r in range(5):
        cr, sizeqr, quor = five_decomp(quo[r], N)  # depth 2: kappa_r + Q_rs
        ckr.append(cr); sizeQrs.extend(sizeqr); quo_rs.extend(quor)
    ckrs = []; sizeQrst = []
    for rs in range(25):
        crs, sizeqrs, quorst = five_decomp(quo_rs[rs], N)  # depth 3: kappa_rs + Q_rst
        ckrs.append(crs); sizeQrst.extend(sizeqrs)
    return dict(ckappa=c0, ckr=tuple(ckr), ckrs=tuple(ckrs),
                sizeQ=sizeQ, sizeQrs=sizeQrs, sizeQrst=sizeQrst)

# ---------- exact Z[zeta_N] arithmetic, N = 5^a ----------
class Cyc:
    """Integer element of Z[zeta_N], N=5^a, as coeff vector of length N (mod x^N-1), reduced to basis on eq."""
    __slots__ = ('N','d','v')
    def __init__(self, N):
        self.N = N
        self.d = N//5           # Phi_N = x^{4d}+x^{3d}+x^{2d}+x^d+1, degree 4d
        self.v = [0]*N
    @staticmethod
    def mono(N, k, cnt=1):
        z = Cyc(N); z.v[k % N] += cnt; return z
    def add(self, o):
        r = Cyc(self.N)
        r.v = [self.v[i]+o.v[i] for i in range(self.N)]
        return r
    def mul(self, o):
        N = self.N; out = [0]*N
        for i in range(N):
            a = self.v[i]
            if a:
                ov = o.v
                for k in range(N):
                    b = ov[k]
                    if b: out[(i+k) % N] += a*b
        r = Cyc(N); r.v = out; return r
    def basis(self):
        # reduce mod Phi_N to basis {zeta^0..zeta^{4d-1}}: zeta^{4d+r} = -(zeta^r+zeta^{d+r}+zeta^{2d+r}+zeta^{3d+r})
        N = self.N; d = self.d; v = self.v[:]
        for p in range(N-1, 4*d-1, -1):
            c = v[p]
            if c:
                r = p - 4*d
                v[p] = 0
                v[r] -= c; v[d+r] -= c; v[2*d+r] -= c; v[3*d+r] -= c
        return tuple(v[:4*d])
    def eq(self, o):
        return self.basis() == o.basis()

# ---------- 5-cores ----------
def fivecores(n, R=18):
    out = []
    for c1 in range(-R, R+1):
        for c2 in range(-R, R+1):
            for c3 in range(-R, R+1):
                for c4 in range(-R, R+1):
                    c0 = -(c1+c2+c3+c4); c = (c0, c1, c2, c3, c4)
                    sz = (5*sum(x*x for x in c) + 2*sum(r*x for r, x in enumerate(c)))//2
                    if 0 <= sz <= n: out.append((c, sz))
    return out

def pcount(N):
    p = [1]+[0]*N
    for k in range(1, N+1):
        for i in range(k, N+1): p[i]+=p[i-k]
    return p

# ---------- level-25 decomposition ----------
def G25(m, N, A0, Ar, b, cores5):
    # sum over 25-cores gamma of size m of zeta^{A0.c(kappa)+sum_r Ar.c(kappa_r)+sum_r b_r|kappa_r|}
    maxt = m // 5
    # per runner r: F_r[t] = sum over 5-cores kappa_r of size t of zeta^{Ar[r].c + b[r]*t}
    Fr = []
    for r in range(5):
        F = defaultdict(lambda: Cyc(N))
        for c, sz in cores5:
            if sz <= maxt:
                e = (sum(Ar[r][i]*c[i] for i in range(5)) + b[r]*sz)
                F[sz] = F[sz].add(Cyc.mono(N, e))
        Fr.append(F)
    K = defaultdict(lambda: Cyc(N))
    for c, sz in cores5:
        if sz <= m:
            e = sum(A0[i]*c[i] for i in range(5))
            K[sz] = K[sz].add(Cyc.mono(N, e))
    D = {0: Cyc.mono(N, 0)}
    for r in range(5):
        ND = defaultdict(lambda: Cyc(N))
        for u, val in D.items():
            for t, fv in Fr[r].items():
                if u+t <= maxt:
                    ND[u+t] = ND[u+t].add(val.mul(fv))
        D = dict(ND)
    out = Cyc(N)
    for u, dval in D.items():
        s_kappa = m - 5*u
        if s_kappa in K:
            out = out.add(dval.mul(K[s_kappa]))
    return out

def W25(j, N, Brs, b):
    # [y^j] prod_{r,s} P(zeta^{Brs[5r+s]+5 b_r} y)   (25 series), level N
    p = pcount(j)
    D = [Cyc(N) for _ in range(j+1)]; D[0] = Cyc.mono(N, 0)
    for r in range(5):
        for s in range(5):
            coef = (Brs[5*r+s] + 5*b[r])
            ND = [Cyc(N) for _ in range(j+1)]
            for u in range(j+1):
                if D[u].v == [0]*N: continue
                for mm in range(j-u+1):
                    if p[mm]:
                        ND[u+mm] = ND[u+mm].add(D[u].mul(Cyc.mono(N, coef*mm, p[mm])))
            D = ND
    return D[j]

# ---------- level-125 decomposition (depth-3 core + depth-3 quotient) ----------
def G125(m, N, A0, Ar, Ars, b, B, cores5):
    # 125-core gamma3 = (kappa, kappa_r (5), kappa_rs (25)) with |kappa|+5 sum|kappa_r|+25 sum|kappa_rs| = m.
    # character (mod 125):
    #   A0.c(kappa) + sum_r Ar.c(kappa_r) + sum_rs Ars.c(kappa_rs)
    #   + sum_r b_r|kappa_r|            (from b_r|Q_r|, the |kappa_r| piece)
    #   + sum_rs (B_rs + 5 b_r)|kappa_rs|   (from B_rs|Q_rs| plus the 5 b_r twist, the |kappa_rs| piece)
    # Enumerate via nested convolution over the 25 depth-2 runners (kappa_rs) then the 5 depth-1 runners (kappa_r)
    # then kappa.  maxt2 = (m)//25 bound on sum|kappa_rs|.
    # Build per-(r,s) factor H_{rs}[t] over 5-cores kappa_rs of size t: zeta^{Ars[5r+s].c + (B_rs+5 b_r)*t}
    # Build per-r factor over kappa_r of size t: zeta^{Ar[r].c + b_r*t}.  Then total size m.
    maxt = m // 5
    # depth-3 cores kappa_rs convolved within runner r over s, giving E_r[u] = sum over (kappa_r0..kappa_r4) total 5-size u
    #  -- but |Q_r-level quotient total| couples: |kappa_r| contributes at scale 1 in the size of Q_r...
    # Size bookkeeping: |gamma3| = |kappa| + 5*sum_r(|kappa_r| + 5*sum_s|kappa_rs|)
    #                            = |kappa| + 5 sum_r|kappa_r| + 25 sum_rs|kappa_rs|.
    # Convolve: for each r, combine kappa_r (weight 5 per unit size) and its 5 kappa_rs (weight 25 per unit size).
    # Represent partial by total contributed size to m.
    # Per (r,s): series over size t_rs: coefficient zeta^{Ars.c + (B_rs+5b_r)t_rs}, contributes 25*t_rs to m.
    # Per r: series over size t_r: zeta^{Ar.c + b_r t_r}, contributes 5*t_r to m.
    # kappa: zeta^{A0.c}, contributes 1*|kappa|.
    # Convolve all, require total = m.
    # size cap: the smallest unit beyond kappa is 5, so cap partial sums by m.
    def core_series(coefc, coeft, scale, cap):
        # dict size_contrib -> Cyc : over 5-cores of size t, zeta^{coefc.c + coeft*t}, contributing scale*t
        F = defaultdict(lambda: Cyc(N))
        for c, sz in cores5:
            contrib = scale*sz
            if contrib <= cap:
                e = sum(coefc[i]*c[i] for i in range(5)) + coeft*sz
                F[contrib] = F[contrib].add(Cyc.mono(N, e))
        return F
    # build D by convolution; start with kappa series (scale 1)
    Dk = core_series(A0, 0, 1, m)
    D = {0: Cyc.mono(N, 0)}
    # convolve the 25 kappa_rs (scale 25) and 5 kappa_r (scale 5)
    factors = []
    for r in range(5):
        factors.append(core_series(Ar[r], b[r], 5, m))        # kappa_r
        for s in range(5):
            factors.append(core_series(Ars[5*r+s], B[5*r+s]+5*b[r], 25, m))  # kappa_rs
    for F in factors:
        ND = defaultdict(lambda: Cyc(N))
        for u, val in D.items():
            for t, fv in F.items():
                if u+t <= m:
                    ND[u+t] = ND[u+t].add(val.mul(fv))
        D = dict(ND)
    out = Cyc(N)
    for u, dval in D.items():
        rem = m - u
        if rem in Dk:
            out = out.add(dval.mul(Dk[rem]))
    return out

def W125(j, N, B, b):
    # [y^j] prod_{r,s} ( sum over depth-3 quotient Q_rs of size... ) -- but depth-2 statistic has NO coeff on
    # depth-3 quotient Q_rst, so |Q_rst| is free.  |Q_rs| = |kappa_rs| + 5 sum_t|Q_rst|; the |kappa_rs| part went
    # into G125.  The remaining 125-quotient variable is (Q_rst), total 125-quotient size j, char
    #   sum_rs (B_rs + 5 b_r) * 5 * sum_t|Q_rst|  (the 5*sum_t|Q_rst| piece of |Q_rs|).
    # = [y^j] prod_{r,s,t} P(zeta^{5(B_rs+5 b_r)} y)   -- 125 series, exponent has a factor 5.
    p = pcount(j)
    D = [Cyc(N) for _ in range(j+1)]; D[0] = Cyc.mono(N, 0)
    for r in range(5):
        for s in range(5):
            coef = 5*(B[5*r+s] + 5*b[r])
            for t in range(5):
                ND = [Cyc(N) for _ in range(j+1)]
                for u in range(j+1):
                    if D[u].v == [0]*N: continue
                    for mm in range(j-u+1):
                        if p[mm]:
                            ND[u+mm] = ND[u+mm].add(D[u].mul(Cyc.mono(N, coef*mm, p[mm])))
                D = ND
    return D[j]

# ---------- checks ----------
def direct(n, N, coefs, data):
    A0, Ar, Ars, b, B = coefs
    out = Cyc(N)
    for it in data:
        s = sum(A0[i]*it['ckappa'][i] for i in range(5))
        for r in range(5):
            s += sum(Ar[r][i]*it['ckr'][r][i] for i in range(5))
            s += b[r]*it['sizeQ'][r]
        for rs in range(25):
            s += sum(Ars[rs][i]*it['ckrs'][rs][i] for i in range(5))
            s += B[rs]*it['sizeQrs'][rs]
        out = out.add(Cyc.mono(N, s))
    return out

def run(n, level, trials, seed):
    N = level
    rng = random.Random(seed*1000+level)
    data = [iterated3(lam, n) for lam in partitions(n)]
    # sanity: size identities (RN-002, adversarial review giro 51): depth 1 |Q_r|=|kappa_r|+5 sum_s|Q_rs| AND
    # depth 2 |Q_rs|=|kappa_rs|+5 sum_t|Q_rst| (the identity that carries the level-125 factorization).
    for it in data[:200]:
        for r in range(5):
            assert it['sizeQ'][r] == core_size(it['ckr'][r]) + 5*sum(it['sizeQrs'][5*r+s] for s in range(5)), "size id depth1"
        for rs in range(25):
            assert it['sizeQrs'][rs] == core_size(it['ckrs'][rs]) + 5*sum(it['sizeQrst'][5*rs+t] for t in range(5)), "size id depth2"
    cores5 = fivecores(n)
    J = n // 25
    okall = True
    for t in range(trials):
        A0 = [rng.randrange(N) for _ in range(5)]
        Ar = [[rng.randrange(N) for _ in range(5)] for _ in range(5)]
        Ars = [[rng.randrange(N) for _ in range(5)] for _ in range(25)]
        b  = [rng.randrange(N) for _ in range(5)]
        B  = [rng.randrange(N) for _ in range(25)]
        lhs = direct(n, N, (A0, Ar, Ars, b, B), data)
        if level == 25:
            # depth-2 statistic at level 25: Ars must be 0 (no depth-3 core coeff) AND B is the Q_rs coeff.
            # Recompute lhs with Ars=0 so it matches the D25 statistic (A0,Ar on cores; b on Q_r; B on Q_rs).
            A0z, Arz = A0, Ar
            lhs = direct(n, N, (A0z, Arz, [[0]*5]*25, b, B), data)
            rhs = Cyc(N)
            for j in range(J+1):
                m = n - 25*j
                if m < 0: continue
                rhs = rhs.add(G25(m, N, A0z, Arz, b, cores5).mul(W25(j, N, B, b)))
        else:  # level 125, depth-2 statistic: Ars=0 (no depth-3 core coeff), B on Q_rs, b on Q_r
            lhs = direct(n, N, (A0, Ar, [[0]*5]*25, b, B), data)
            J125 = n // 125
            rhs = Cyc(N)
            for j in range(J125+1):
                m = n - 125*j
                if m < 0: continue
                rhs = rhs.add(G125(m, N, A0, Ar, [[0]*5]*25, b, B, cores5).mul(W125(j, N, B, b)))
        ok = lhs.eq(rhs)
        okall &= ok
        print(f"  level {level} n={n} trial {t}: {'OK' if ok else 'MISMATCH'}")
        if not ok:
            print("   lhs:", lhs.basis()[:12])
            print("   rhs:", rhs.basis()[:12])
    print(f"level {level} n={n}: {'ALL OK' if okall else 'FAIL'} (J={J}, #part={len(data)})")
    return okall

def core_size(c):
    return (5*sum(x*x for x in c) + 2*sum(r*x for r, x in enumerate(c)))//2

if __name__ == "__main__":
    lv = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    ns = [int(x) for x in sys.argv[2:]] or [26, 29, 49]
    allok = True
    for n in ns:
        allok &= run(n, lv, trials=4, seed=n)
    print("OVERALL:", "ALL OK" if allok else "FAIL")
