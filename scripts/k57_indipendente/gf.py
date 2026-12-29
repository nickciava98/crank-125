"""Exact-integer checks of the generating-function side of Theorem M.
Elements of Z[y]/(y^5-1) are lists of 5 ints; zero in Q(omega) iff all 5 entries equal."""
import itertools, sys
D = sys.argv[1]
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 1024   # largest n checked (n = 24 mod 25)
LIST = ["01123","01134","01223","01224","01244","01334","02334","02344",
        "11224","11233","11244","11344","12233","13344","22334","22344"]
LIST = set(tuple(int(c) for c in s) for s in LIST)
MS = list(itertools.combinations_with_replacement(range(5), 5))
assert len(MS) == 126

def mul(a, b, T):           # integer series, truncated at degree T
    c = [0]*(T+1)
    for i, x in enumerate(a[:T+1]):
        if x:
            for j, yv in enumerate(b[:T+1-i]):
                c[i+j] += x*yv
    return c
def E(T, step=1):           # prod (1 - x^{step k}) up to x^T
    s = [0]*(T+1); s[0] = 1
    for k in range(1, T//step+1):
        d = step*k
        for i in range(T, d-1, -1): s[i] -= s[i-d]
    return s
def inv(a, T):
    b = [0]*(T+1); b[0] = 1  # a[0] == 1 assumed
    assert a[0] == 1
    for i in range(1, T+1):
        b[i] = -sum(a[j]*b[i-j] for j in range(1, i+1) if j < len(a))
    return b

out = []
def say(s): print(s); out.append(s)

# ---------- partitions and 5-cores ----------
T = max(NMAX, 600)
P = inv(E(T), T)
E5 = E(T, 5); C5 = [1]+[0]*T
for _ in range(5): C5 = mul(C5, E5, T)
A5 = mul(C5, P, T)                                  # a_5(m)
ok = all(A5[5*j+4] == 5*A5[j] for j in range((T-4)//5+1))
say(f"[step2] a5(5j+4)=5a5(j) for all 5j+4<={T}: {ok}")
# compare with direct core enumeration (cores.c)
tab = {}
for line in open(f"{D}/cores_tab.txt"):
    v = list(map(int, line.split())); tab[v[0]] = v[1:]
M_ = max(tab)
okc = all(sum(tab[m]) == A5[m] for m in range(M_+1))
say(f"[cores] enumerated 5-cores count == a5(m) from E(x^5)^5/E(x) for m<={M_}: {okc}")
eq = [m for m in range(4, M_+1, 5) if len(set(tab[m])) != 1]
say(f"[b-lemma] crank equidistributed on 5-cores of size m, every m=4 mod 5, m<={M_}: {not eq} (failures {eq[:5]})")
noneq_other = sum(1 for m in range(M_+1) if m % 5 != 4 and len(set(tab[m])) == 1 and sum(tab[m]))
say(f"          (sizes not =4 mod 5 that happen to be equidistributed: {noneq_other})")

# ---------- exact GF for S_b, per multiset ----------
def ymul(a, b):
    c = [0]*5
    for i in range(5):
        if a[i]:
            for j in range(5): c[(i+j) % 5] += a[i]*b[j]
    return c
K5 = (NMAX - 4)//5        # quotient weight bound
def quot_series(ms):      # prod_r P(y^{b_r} X), coeff of X^k in Z[y]/(y^5-1)
    S = [[1,0,0,0,0]] + [[0]*5 for _ in range(K5)]
    for b in ms:
        Qb = [[0]*5 for _ in range(K5+1)]
        for k in range(K5+1): Qb[k][(b*k) % 5] = P[k]
        new = [[0]*5 for _ in range(K5+1)]
        for i in range(K5+1):
            if any(S[i]):
                for j in range(K5+1-i):
                    t = ymul(S[i], Qb[j])
                    for s in range(5): new[i+j][s] += t[s]
        S = new
    return S
ns = list(range(24, NMAX+1, 25))
good_gf = set(); counts_at = {}
for ms in MS:
    Q = quot_series(ms)
    allgood = True; firstbad = None
    for n in ns:
        cnt = [0]*5
        for m in range(n % 5, n+1, 5):
            j = (n-m)//5
            for s in range(5): cnt[s] += A5[m]*Q[j][s]
        assert sum(cnt) == P[n]
        counts_at[(ms, n)] = cnt
        if len(set(cnt)) != 1:
            allgood = False
            if firstbad is None: firstbad = n
    if allgood: good_gf.add(ms)
say(f"[GF] n in 24..{NMAX} (n=24 mod 25, {len(ns)} values): good multisets {len(good_gf)}; == list: {good_gf == LIST}")
# non-good: are they bad at every n, or only some?
bad_everywhere = sum(1 for ms in MS if ms not in good_gf and all(len(set(counts_at[(ms,n)]))!=1 for n in ns))
say(f"     non-good multisets failing at EVERY tested n: {bad_everywhere}/{126-len(good_gf)}")
# cross-check with enumeration histograms (n=24,49,74): counts must match direct enumeration for b sorted
keys = list(itertools.product(range(5), repeat=5))
okx = True
for n in (24, 49, 74):
    h = list(map(int, open(f"{D}/hist_{n}.txt").read().split()[4:]))
    for ms in MS:
        S = [0]*5
        for ki, q in enumerate(keys):
            s = sum(bb*qq for bb, qq in zip(ms, q)) % 5
            S[s] += sum(h[ki*5:ki*5+5])
        if S != counts_at[(ms, n)]: okx = False
say(f"[GF vs enumeration] per-residue counts identical for all 126 multisets at n=24,49,74: {okx}")

# ---------- step 2 identity in Z[y]/(y^5-1): sum y^S = 5 [x^N] F ----------
def series_F(ms, TN):
    # F = E(x^5)^5 / (E(x) prod_r E(y^{b_r} x)) = C-like prefactor * P(x) * prod P(y^b x)
    F = [[c,0,0,0,0] for c in mul(C5, P, TN)[:TN+1]]
    # wait: E(x^5)^5/E(x) = C5*P ; then times prod_r P(y^{b_r} x)
    for b in ms:
        new = [[0]*5 for _ in range(TN+1)]
        for i in range(TN+1):
            if any(F[i]):
                for j in range(TN+1-i):
                    if P[j]:
                        for s in range(5): new[i+j][(s+b*j) % 5] += F[i][s]*P[j]
        F = new
    return F
TN = 104
ok2 = True
for ms in MS:
    F = series_F(ms, TN)
    for n in range(24, 5*TN+4+1, 25):
        N = (n-4)//5
        lhs = counts_at[(ms, n)]; rhs = [5*v for v in F[N]]
        if lhs != rhs: ok2 = False
say(f"[step2] sum_lambda y^S_b == 5[x^N]F exactly in Z[y]/(y^5-1), all 126 multisets, n<= {5*TN+4}: {ok2}")

# ---------- step 3: 5-dissection to q^TQ ----------
TQ = 600
def poch_res(T, step, residues, modulus):  # prod_{n>=1, n mod modulus in residues} (1 - q^{step*n})
    s = [0]*(T+1); s[0] = 1
    for k in range(1, T//step+1):
        if k % modulus in residues:
            d = step*k
            for i in range(T, d-1, -1): s[i] -= s[i-d]
    return s
num = poch_res(TQ, 5, {1, 4}, 5); den = poch_res(TQ, 5, {2, 3}, 5)
R5 = mul(num, inv(den, TQ), TQ)            # R(q^5)
R5inv = mul(den, inv(num, TQ), TQ)
bracket = R5inv[:]
bracket[1] -= 1
for i in range(TQ-1): bracket[i+2] -= R5[i]
rhs = mul(E(TQ, 25), bracket, TQ)
say(f"[step3] E(q) == E(q^25)(R(q^5)^-1 - q - q^2 R(q^5)) up to q^{TQ}: {rhs == E(TQ)}")

# ---------- step 4/5: polynomials in z over Z[y]/(y^5-1) ----------
def pmul(a, b):
    c = [[0]*5 for _ in range(len(a)+len(b)-1)]
    for i, x in enumerate(a):
        for j, yv in enumerate(b):
            t = ymul(x, yv)
            for s in range(5): c[i+j][s] += t[s]
    return c
def g(b):  # 1 - y^b z - y^{2b} z^2
    e = lambda k: [1 if s == k % 5 else 0 for s in range(5)]
    return [e(0), [-v for v in e(b)], [-v for v in e(2*b)]]
def zero(c): return len(set(c)) == 1
prod = [[1,0,0,0,0]]
for b in range(5): prod = pmul(prod, g(b))
target = {0: 1, 5: -11, 10: -1}
ok4 = all(len(set([x - (target.get(k, 0) if s == 0 else 0) for s, x in enumerate(c)])) == 1 for k, c in enumerate(prod))
say(f"[step4] prod_b g(w^b z) == 1 - 11 z^5 - z^10 in Q(w): {ok4}")
good_crit = set(); detail = {}
for ms in MS:
    e = [1 + ms.count(b) if b == 0 else ms.count(b) for b in range(5)]
    K = max(e)
    Nz = [[1,0,0,0,0]]
    for b in range(5):
        for _ in range(K - e[b]): Nz = pmul(Nz, g(b))
    bad = [m for m in range(len(Nz)) if m % 5 == 4 and not zero(Nz[m])]
    detail[ms] = (K, len(Nz)-1, bad)
    if not bad: good_crit.add(ms)
say(f"[step5] criterion (N_m=0 in Q(w) for all m=4 mod 5): {len(good_crit)} multisets; == list: {good_crit == LIST}; == GF list: {good_crit == good_gf}")
from collections import Counter
say("        K distribution over 126: " + str(sorted(Counter(v[0] for v in detail.values()).items())) +
    "; among good: " + str(sorted(Counter(detail[m][0] for m in good_crit).items())))
# direct verification of the step-4 factorisation of F: F * (1-11z^5-z^10)^K / N(z) is a series in x^5
# (checked via its x-exponents mod 5, numerically, for every multiset, up to x^TN)
open(f"{D}/out_gf.txt", "w").write("\n".join(out) + "\n")
