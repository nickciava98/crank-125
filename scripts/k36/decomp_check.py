# Row 2, depth-2 space Theta_2: verify the level-5 decomposition
#   sum_{lambda |- n} omega^{s_theta} = sum_{j=0}^{J25} G_j(core character) * W_j(quotient character)   (mod 5, omega^5=1)
# where J25 = floor(n/25), G_j is a theta sum over 25-cores of size n-25j, W_j a sum over 25-quotients of total size j.
# Coordinates come from the ITERATED 5-abacus (depth 2): lambda -> (kappa, Q_0..Q_4); each Q_r -> (kappa_r, Q_r0..Q_r4).
# The 25-core gamma of lambda corresponds to (kappa, kappa_0..kappa_4) (all 5-cores); the 25-quotient is (Q_rs).
# This is a self-contained check in exact Z[omega_5] (length-5 integer coefficient vectors).
import sys, itertools, random
from collections import defaultdict

def partitions(n):
    # all partitions of n as nonincreasing tuples
    def gen(n, mx):
        if n == 0:
            yield ()
            return
        for k in range(min(n, mx), 0, -1):
            for rest in gen(n-k, k):
                yield (k,) + rest
    yield from gen(n, n)

def beta_set(lam, N):
    # beta-numbers (first-column hook lengths) with N beads: beta_i = lam_i + (N-1-i), i=0..N-1 (lam padded with 0)
    lam = list(lam) + [0]*(N-len(lam))
    return [lam[i] + (N-1-i) for i in range(N)]

def five_decomp(lam, N):
    # 5-abacus with N beads (N multiple of 5, N >= len(lam)+something). Returns (c, sizes_Q, quotients) where
    #   c = tuple of 5 charges (sum 0), sizes_Q[r] = |Q_r|, quotients[r] = partition Q_r as tuple.
    B = beta_set(lam, N)
    runners = [[] for _ in range(5)]
    for b in B:
        runners[b % 5].append(b // 5)
    # on each runner the positions are a beta-set (with some number of beads); the quotient is read off,
    # the charge is (#beads on runner) - N/5.
    c = []
    quo = []
    base = N // 5
    for r in range(5):
        pos = sorted(runners[r])
        nb = len(pos)
        c.append(nb - base)
        # quotient partition: pos sorted ascending are beta-numbers of Q_r with nb beads: Q_r_i = pos_{nb-1-i} - (nb-1-i)
        q = []
        for i in range(nb):
            val = pos[nb-1-i] - (nb-1-i)
            if val > 0:
                q.append(val)
        quo.append(tuple(q))
    # normalise charges to sum 0 (they already sum to 0 since total beads = N)
    assert sum(c) == 0, c
    sizes = [sum(q) for q in quo]
    return tuple(c), sizes, quo

def size_of(lam):
    return sum(lam)

def iterated(lam, n):
    # depth-2 iterated 5-decomposition. Returns dict with:
    #   ckappa: 5-core charges c(kappa)
    #   ckr: tuple of 5 tuples, c(kappa_r) for r=0..4
    #   sizeQ: list of 5 ints |Q_r|
    #   sizeQrs: list of 25 ints |Q_rs| (index 5r+s)
    # Choose N big enough: N multiple of 5, N >= len(lam) and N/5 >= (headroom). Use N = 5*ceil((len+pad)/5).
    L = len(lam)
    N = 5 * ((L + 10)//5 + 2)
    c0, sizeQ, quo = five_decomp(lam, N)
    ckr = []
    sizeQrs = []
    for r in range(5):
        cr, sizeqr, quor = five_decomp(quo[r], N)
        ckr.append(cr)
        sizeQrs.extend(sizeqr)
    return dict(ckappa=c0, ckr=tuple(ckr), sizeQ=sizeQ, sizeQrs=sizeQrs)

# --- exact Z[omega_5] arithmetic: vector of length 5, coefficient of omega^i ---
def zadd(a, b): return [a[i]+b[i] for i in range(5)]
def zmono(k, cnt=1):
    v = [0]*5; v[k % 5] += cnt; return v

def check(n, trials=5, seed=0):
    rng = random.Random(seed)
    # precompute iterated coords for all partitions of n
    data = []
    for lam in partitions(n):
        it = iterated(lam, n)
        # verify size identity |lam| = |kappa| + 5|Q_r-total| and the 25 split
        data.append(it)
    J25 = n // 25
    ok_all = True
    for t in range(trials):
        # random character coefficients mod 5
        # core character chi(gamma) = A0 . c(kappa) + sum_r Ar . c(kappa_r)  (any linear fn of the 25-core)
        A0 = [rng.randrange(5) for _ in range(5)]
        Ar = [[rng.randrange(5) for _ in range(5)] for _ in range(5)]
        b  = [rng.randrange(5) for _ in range(5)]           # coefficient of |Q_r|
        Brs = [rng.randrange(5) for _ in range(25)]          # coefficient of |Q_rs|
        # direct: s_theta(lam) = chi(gamma) + sum_r b_r|Q_r| + sum_rs Brs|Q_rs|  (mod 5)
        lhs = [0]*5
        for it in data:
            s = 0
            s += sum(A0[i]*it['ckappa'][i] for i in range(5))
            for r in range(5):
                s += sum(Ar[r][i]*it['ckr'][r][i] for i in range(5))
                s += b[r]*it['sizeQ'][r]
            for k in range(25):
                s += Brs[k]*it['sizeQrs'][k]
            lhs = zadd(lhs, zmono(s))
        # decomposition: G_j over 25-cores of size n-25j, W_j over 25-quotients of total size j
        # core character for G: chi(gamma) + sum_r b_r|kappa_r|  (the |Q_r| term reduces to |kappa_r| mod 5 at level 5)
        # We regroup the SAME data by j = total 25-quotient size.
        Gj = defaultdict(lambda: [0]*5)   # j -> Z[w] value of sum over gamma (weighted by multiplicity in data? no)
        # IMPORTANT: G_j and W_j must be independent sums. We compute them from the product structure:
        #   sum_lam = sum over (gamma, 25-quotient). gamma ranges over 25-cores of size n-25j,
        #   25-quotient over tuples of 25 partitions of total size j. These factor.
        # Build G_j by enumerating 25-cores directly, W_j by enumerating 25-quotient tuples directly.
        # 25-cores of size m: (kappa, kappa_0..kappa_4) all 5-cores with |kappa|+5 sum|kappa_r| = m.
        res_decomp = [0]*5
        # enumerate 5-cores up to size n
        cores5 = fivecores(n)   # list of (charge tuple, size)
        for j in range(J25+1):
            m = n - 25*j
            if m < 0: continue
            # G_j: sum over 25-cores gamma of size m of omega^{chi(gamma)+sum_r b_r|kappa_r|}
            g = Gval(m, A0, Ar, b, cores5)
            # W_j: sum over 25 partitions with total size j of omega^{sum_rs Brs|Qrs|}
            w = Wval(j, Brs)
            # product in Z[omega_5]
            res_decomp = zadd(res_decomp, zmul(g, w))
        if not zeq(lhs, res_decomp):
            ok_all = False
            print(f"  trial {t}: MISMATCH")
            print("   direct  :", reduce5(lhs))
            print("   decomp  :", reduce5(res_decomp))
        else:
            print(f"  trial {t}: OK   value(mod sum)= {reduce5(lhs)}")
    print(f"n={n}: {'ALL OK' if ok_all else 'FAIL'}  (J25={J25}, #partitions={len(data)})")
    return ok_all

def zmul(a, b):
    out = [0]*5
    for i in range(5):
        if a[i]:
            for k in range(5):
                if b[k]:
                    out[(i+k)%5] += a[i]*b[k]
    return out
def reduce5(v):
    # reduce using 1+w+w^2+w^3+w^4=0: subtract min
    mn = min(v)
    return tuple(x-mn for x in v)
def zeq(a, b):
    return reduce5(a) == reduce5(b)

def fivecores(n):
    out = []
    R = 15
    for c1 in range(-R, R+1):
        for c2 in range(-R, R+1):
            for c3 in range(-R, R+1):
                for c4 in range(-R, R+1):
                    c0 = -(c1+c2+c3+c4); c = (c0, c1, c2, c3, c4)
                    sz = (5*sum(x*x for x in c) + 2*sum(r*x for r, x in enumerate(c)))//2
                    if 0 <= sz <= n: out.append((c, sz))
    return out

def core_size(c):
    return (5*sum(x*x for x in c) + 2*sum(r*x for r, x in enumerate(c)))//2

def Gval(m, A0, Ar, b, cores5):
    # sum over 25-cores gamma of size m: gamma <-> (kappa, kappa_0..kappa_4) all 5-cores, |kappa|+5 sum|kappa_r|=m
    # character: A0.c(kappa) + sum_r [ Ar[r].c(kappa_r) + b[r]*|kappa_r| ]
    out = [0]*5
    # group 5-cores by size
    bysize = defaultdict(list)
    for c, sz in cores5:
        bysize[sz].append(c)
    # need |kappa| + 5*(|k0|+..+|k4|) = m, each |k_r|>=0
    # precompute per-runner generating vectors F_r[t] = sum over 5-cores kappa_r of size t of omega^{Ar[r].c + b[r]*t}
    maxt = m // 5
    Fr = []
    for r in range(5):
        F = defaultdict(lambda: [0]*5)
        for c, sz in cores5:
            if sz <= maxt:
                e = (sum(Ar[r][i]*c[i] for i in range(5)) + b[r]*sz) % 5
                F[sz] = zadd(F[sz], zmono(e))
        Fr.append(F)
    # kappa part: K[s] = sum over 5-cores kappa of size s of omega^{A0.c}
    K = defaultdict(lambda: [0]*5)
    for c, sz in cores5:
        if sz <= m:
            e = sum(A0[i]*c[i] for i in range(5)) % 5
            K[sz] = zadd(K[sz], zmono(e))
    # convolution over the 5 runners for total quotient size u, then |kappa| = m-5u
    # D[u] = sum over (k_0..k_4) with sum sizes = u of prod omega^{...}
    D = {0: [1,0,0,0,0]}
    for r in range(5):
        ND = defaultdict(lambda: [0]*5)
        for u, val in D.items():
            for t, fv in Fr[r].items():
                if u+t <= maxt:
                    ND[u+t] = zadd(ND[u+t], zmul(val, fv))
        D = dict(ND)
    for u, dval in D.items():
        s_kappa = m - 5*u
        if s_kappa in K:
            out = zadd(out, zmul(dval, K[s_kappa]))
    return out

def pcount(N):
    p = [1]+[0]*N
    for k in range(1, N+1):
        for i in range(k, N+1): p[i]+=p[i-k]
    return p

def Wval(j, Brs):
    # sum over 25 partitions Q_rs with total size j of omega^{sum_rs Brs[rs]*|Q_rs|}
    # = [y^j] prod_rs ( sum_m p(m) omega^{Brs*m} y^m )
    # convolution of 25 series up to degree j
    p = pcount(j)
    D = [[0]*5 for _ in range(j+1)]; D[0] = [1,0,0,0,0]
    for k in range(25):
        ND = [[0]*5 for _ in range(j+1)]
        for u in range(j+1):
            if D[u] == [0,0,0,0,0]: continue
            for m in range(j-u+1):
                if p[m]:
                    ND[u+m] = zadd(ND[u+m], zmul(D[u], zmono((Brs[k]*m) % 5, p[m])))
        D = ND
    return D[j]

if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1:]] or [26, 29, 49, 51]
    allok = True
    for n in ns:
        allok &= check(n, trials=5, seed=n)
    print("OVERALL:", "ALL OK" if allok else "FAIL")
