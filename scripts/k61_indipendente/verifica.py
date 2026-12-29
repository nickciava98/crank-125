import itertools
import sys
from math import comb

D = 1600


def mul(a, b, d=D):
    r = [0] * (d + 1)
    for i, x in enumerate(a):
        if x == 0 or i > d:
            continue
        for j in range(0, d + 1 - i):
            y = b[j] if j < len(b) else 0
            if y:
                r[i + j] += x * y
    return r


def E(k, d=D):
    # Euler product prod(1-q^{kn}) via pentagonal theorem
    r = [0] * (d + 1)
    m = 0
    while True:
        done = True
        for g in ([m * (3 * m - 1) // 2, m * (3 * m + 1) // 2] if m > 0 else [0]):
            if k * g <= d:
                r[k * g] += (-1) ** m
                done = False
        if done and m > 0:
            break
        m += 1
    return r


def inv(a, d=D):
    r = [0] * (d + 1)
    r[0] = 1
    for n in range(1, d + 1):
        s = 0
        for i in range(1, n + 1):
            if a[i]:
                s += a[i] * r[n - i]
        r[n] = -s
    return r


def power(a, e, d=D):
    r = [1] + [0] * d
    for _ in range(e):
        r = mul(r, a, d)
    return r


out = []


def log(s):
    print(s)
    out.append(s)


E1 = E(1)
E5 = E(5)
P = inv(E1)  # p(n)
d2 = 400
E1s = E1[:d2 + 1]
E5s = E5[:d2 + 1]
iE1 = P[:d2 + 1]
a5 = mul(power(E5s, 5, d2), iE1, d2)
p5 = power(iE1, 5, d2)

# ---------- direct checks of building blocks ----------
def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def hooks(lam):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, r in enumerate(lam):
        for j in range(r):
            yield (r - j - 1) + (conj[j] - i - 1) + 1


def is_core(lam, t):
    return all(h % t for h in hooks(lam))


allparts = {n: list(partitions(n)) for n in range(0, 26)}
ok = all(len(allparts[n]) == P[n] for n in range(26))
log(f"[base] p(n) per enumerazione = serie, n<=25: {ok}; p(24)={len(allparts[24])}")
core_ok = all(sum(1 for l in allparts[n] if is_core(l, 5)) == a5[n] for n in range(21))
log(f"[base] a5(m) per test dei ganci = coeff. E5^5/E1, m<=20: {core_ok}; a5[0..12]={a5[:13]}")


def ntuples(w, k):
    # number of k-tuples of partitions total size w, by direct enumeration
    if k == 1:
        return len(allparts[w])
    return sum(len(allparts[i]) * ntuples(w - i, k - 1) for i in range(w + 1))


p5_ok = all(ntuples(w, 5) == p5[w] for w in range(13))
log(f"[base] p5(w) per enumerazione diretta delle 5-uple = 1/E1^5, w<=12: {p5_ok}")

# ---------- x_k ----------
MX = 200
base = mul(power(E5s[:MX + 1], 6, MX), power(iE1[:MX + 1], 7, MX), MX)  # E5^6/E1^7
ratio = mul(power(E5s[:MX + 1], 6, MX), power(iE1[:MX + 1], 6, MX), MX)  # E5^6/E1^6
x = [base]
for k in range(1, 5):
    nxt = mul(x[-1], ratio, MX)
    nxt = [0] + nxt[:MX]  # times q
    x.append(nxt)


def A0(K):
    N = 5 * K + 4
    s = sum(a5[N - w] * p5[w] for w in range(N + 1) if w % 5)
    assert s % 5 == 0
    return s // 5


def B(M):
    return sum(a5[M - j] * p5[5 * j] for j in range(M + 1))


# ---------- 1 ----------
KMAX = 60
f1 = []
for K in range(KMAX + 1):
    M = K
    xs = [x[k][M] for k in range(5)]
    b = xs[0] + 500 * xs[1] + 25000 * xs[2] + 390625 * xs[3] + 1953125 * xs[4]
    a = 62 * xs[0] + 6000 * xs[1] + 171875 * xs[2] + 1953125 * xs[3] + 7812500 * xs[4]
    if b != B(M) or a != A0(K) or 25 * (A0(K) + B(M)) != P[25 * K + 24]:
        f1.append(K)
log(f"[1] K=M=0..{KMAX}: fallimenti {f1} -> {'PASS' if not f1 else 'FAIL'}")
log(f"[1] K=0: |A0|={A0(0)} |B|={B(0)} 25*(sum)={25*(A0(0)+B(0))} p(24)={P[24]}")
log(f"[1] K=60: |A0|={A0(60)} |B|={B(60)} p(1524)={P[1524]}")
# direct for K=0: A0 = (1/5) sum over pairs (core of size N-w, 5-tuple size w), 5∤w
dA = sum(sum(1 for l in allparts[4 - w] if is_core(l, 5)) * ntuples(w, 5) for w in range(5) if w % 5) // 5
dB = sum(sum(1 for l in allparts[0 - j] if is_core(l, 5)) * ntuples(5 * j, 5) for j in range(1))
log(f"[1] K=0 per enumerazione diretta: |A0|={dA}, |B|={dB}, x0(0)={x[0][0]}")
dA1 = sum(sum(1 for l in allparts[9 - w] if is_core(l, 5)) * ntuples(w, 5) for w in range(10) if w % 5) // 5
dB1 = sum(sum(1 for l in allparts[1 - j] if is_core(l, 5)) * ntuples(5 * j, 5) for j in range(2))
log(f"[1] K=1 per enumerazione diretta: |A0|={dA1} (serie {A0(1)}), |B|={dB1} (serie {B(1)}), p(49)={P[49]}")

# ---------- 2 ----------
bad2 = [M for M in range(MX + 1) if M % 5 in (2, 3, 4) and x[0][M] % 5]
log(f"[2] M<=200, M≡2,3,4 mod 5: x0 non ≡0 in {bad2} -> {'PASS' if not bad2 else 'FAIL'}")
log(f"[2] (controllo) M≡0,1 con x0≢0 mod 5: {sum(1 for M in range(MX+1) if M%5 in (0,1) and x[0][M]%5)} casi")

# ---------- 3 ----------
nmul = 0
good = 0
fails3 = []
report = []
for K in range(41):
    if A0(K) % 5:
        continue
    nmul += 1
    N = 5 * K + 4
    Tc = []
    for c in range(1, 5):
        s = sum(a5[N - w] * p5[w] for w in range(N + 1) if w % 5 == c)
        assert s % 5 == 0
        Tc.append(s // 5)
    T25 = []
    for c in range(25):
        if c % 5 == 0:
            continue
        s = sum(a5[N - w] * p5[w] for w in range(N + 1) if w % 25 == c)
        T25.append(s // 5)
    nz = sum(1 for t in T25 if t % 5)
    if all(t % 5 == 0 for t in Tc) and nz > 0:
        good += 1
    else:
        fails3.append(K)
    report.append(f"K={K}:nz25={nz}")
p5mod = all(p5[w] % 5 == 0 for w in range(1, d2 + 1) if w % 5)
log(f"[3] p5(w)≡0 mod 5 per 5∤w, w<={d2}: {p5mod}")
log(f"[3] K<=40 con 5 | |A0|: {nmul}; con tutte T_c≡0 e almeno una classe mod 25 ≢0: {good}; fallimenti {fails3} -> {'PASS' if not fails3 else 'FAIL'}")
log("[3] classi mod 25 non nulle mod 5: " + ", ".join(report))
log(f"[3] K con 5∤|A0| (K<=40): {[K for K in range(41) if A0(K)%5]}")

# ---------- 4 ----------
def tuples_of(w, k):
    if k == 0:
        if w == 0:
            yield ()
        return
    for i in range(w + 1):
        for lam in allparts[i]:
            for rest in tuples_of(w - i, k - 1):
                yield (lam,) + rest


def minzero(T):
    sets = [set(c) for c in T]
    return not (sets[0] & sets[1] & sets[2] & sets[3] & sets[4])


cores = {n: [l for l in allparts[n] if is_core(l, 5)] for n in range(8)}
res4 = []
fix = 0
for M in range(8):
    cnt = 0
    for kc in range(M + 1):
        for r in range(M - kc + 1):
            t = M - kc - r
            Ts = [T for T in tuples_of(t, 5) if minzero(T)]
            for T in Ts:
                if t > 0 and T[1:] + T[:1] == T:
                    fix += 1
            cnt += len(cores[kc]) * len(allparts[r]) * len(Ts)
    res4.append((M, cnt, x[0][M]))
ok4 = all(c == v for _, c, v in res4)
log(f"[4] |X0(M)| enumerato vs x0(M), M<=7: {res4} -> {'PASS' if ok4 else 'FAIL'}")
log(f"[4] punti fissi della rotazione con T non vuoto: {fix} -> {'PASS' if fix == 0 else 'FAIL'}")

# ---------- 5 ----------
G = 300
g = mul(E5s[:G + 1], power(iE1[:G + 1], 5, G), G)  # E5/E1^5
gdir = [sum(1 for T in tuples_of(t, 5) if minzero(T)) for t in range(8)]
log(f"[5] g(t) enumerato t<=7: {gdir}; serie E5/E1^5: {g[:8]} -> {gdir == g[:8]}")


def sigma3(n):
    return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)


bad5 = [t for t in range(1, G + 1) if t % 5 and (g[t] % 5 or (g[t] // 5 - sigma3(t)) % 5)]
log(f"[5] g(t)/5 ≡ σ3(t) mod 5, 5∤t, t<=300: fallimenti {bad5} -> {'PASS' if not bad5 else 'FAIL'}")
bad5b = []
for k in range(1, 51):
    if k % 5 == 0:
        continue
    formula = comb(k + 4, 4) - comb(k - 1, 4)
    if k <= 20:
        cnt = sum(1 for v in itertools.product(range(k + 1), repeat=4) if sum(v) <= k and min(min(v), k - sum(v)) == 0)
    else:
        cnt = formula
    formula = comb(k + 4, 4) - comb(k - 1, 4)
    if cnt != formula or cnt % 5 or cnt // 5 != (k ** 3 + 5 * k) // 6 or (k ** 3 + 5 * k) % 6:
        bad5b.append(k)
log(f"[5] vettori in N^5 somma k, min 0, /5 = (k^3+5k)/6, 5∤k, k<=50 (enumerazione diretta k<=20, inclusione-esclusione C(k+4,4)-C(k-1,4) fino a 50): fallimenti {bad5b} -> {'PASS' if not bad5b else 'FAIL'}")

with open(sys.argv[1], "w") as fh:
    fh.write("\n".join(out) + "\n")
