"""Riga 12, giro 81: prototipo del certificato del Teorema G nella forma che va in Lean (lean-pi, `Pi/G*.lean`).

Statistica s(λ) = a·c(κ) + b·m (mod 125), c = (c1, c2, c3, c4) le cariche del 5-nucleo κ (C4 di lean-pi, c0 = −Σ),
m_r = |Q_r| le taglie del 5-quoziente; v = (a1..a4, b0..b4) ∈ (Z/125)^9.
Legge (Littlewood): #{λ ⊢ n : nucleo di cariche c, taglie m} = [size2(c) = 2(n − 5|m|)] · Π_r p(m_r), quindi
T(v) = Σ_λ g^{s(λ)} = Σ_w A_w(a) B_w(b) in F_P, A_w(a) = Σ_{size2 c = 2(n−5w)} g^{a·c}, B_w(b) = [q^w] Π_r Σ_k p(k) g^{b_r k} q^k.
Equidistribuita mod 125 ⇒ T(v) = T(5v) = T(25v) = 0 in F_P per ogni P ≡ 1 (mod 125) (g di ordine 125).
Normalizzazione: v ≢ 0 (mod 5) (altrimenti s ∈ 5Z non è equidistribuita); moltiplicando per un'unità, la prima
coordinata non nulla mod 5, di indice i, vale 1 mod 125. Livelli: 5 (T(25x), x_j = 0 per j < i, x_i = 1),
25 (T(5x + 25y), y_i = 0), 125 (T(z + 25t), t_i = 0, z = x + 5y).
Uso: gproto.py n [campione_livello125]
"""
import sys, time, itertools
import numpy as np

P1, G1 = 268430251, 156922081
P2, G2 = 268429751, 261173060


def size2(c):
    s = sum(c)
    return 5 * (s * s + sum(x * x for x in c)) + 2 * (c[0] + 2 * c[1] + 3 * c[2] + 4 * c[3])


def cores_by_w(n):
    W = n // 5
    out = {w: [] for w in range(W + 1)}
    B = int((2 * n / 5) ** 0.5) + 3
    for c in itertools.product(range(-B, B + 1), repeat=4):
        s2 = size2(c)
        if s2 % 2 == 0 and 0 <= s2 // 2 <= n and (n - s2 // 2) % 5 == 0:
            out[(n - s2 // 2) // 5].append(c)
    return out


def parts(N):
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for j in range(k, N + 1):
            p[j] += p[j - k]
    return p


n = int(sys.argv[1])
SAMPLE = int(sys.argv[2]) if len(sys.argv) > 2 else 200
W = n // 5
CW = cores_by_w(n)
pk = parts(W)
print(f"n = {n}: nuclei per w {[len(CW[w]) for w in range(W + 1)]}, totale {sum(len(v) for v in CW.values())}")
# controllo: Σ_w #nuclei(n−5w) · #composizioni pesate = p(n)
from math import prod
pn = parts(n)[n]
tot = 0
for w in range(W + 1):
    bw = sum(prod(pk[x] for x in m) for m in itertools.product(range(w + 1), repeat=5) if sum(m) == w)
    tot += len(CW[w]) * bw
print("controllo legge:", tot, "p(n) =", pn, "OK" if tot == pn else "DIVERSO")

T5 = np.array(list(itertools.product(range(5), repeat=4)), dtype=np.int64)   # 625 x 4, t_a
T5b = np.array(list(itertools.product(range(5), repeat=5)), dtype=np.int64)  # 3125 x 5, t_b
allcores = np.array([c for w in range(W + 1) for c in CW[w]], dtype=np.int64)
wof = np.array([w for w in range(W + 1) for c in CW[w]], dtype=np.int64)
pk_arr = np.array(pk, dtype=np.int64)


def table(u, P, g):
    """T(u + 25 t) per t ∈ (Z/5)^9, come matrice 625 x 3125 (t_a, t_b) mod P."""
    gp = np.array([pow(g, e, P) for e in range(125)], dtype=np.int64)
    ua, ub = np.array(u[:4]), np.array(u[4:])
    # A: 625 x (W+1)
    ex = (allcores @ ua)[None, :] + 25 * (T5 @ allcores.T)          # 625 x K
    vals = gp[ex % 125]
    A = np.zeros((625, W + 1), dtype=np.int64)
    for w in range(W + 1):
        A[:, w] = vals[:, wof == w].sum(axis=1) % P
    # B: 3125 x (W+1), prodotto dei 5 polinomi troncati
    k = np.arange(W + 1)
    res = np.zeros((1, W + 1), dtype=np.int64); res[0, 0] = 1
    for r in range(5):
        fac = np.stack([(pk_arr * gp[((ub[r] + 25 * t) * k) % 125]) % P for t in range(5)])  # 5 x (W+1)
        new = np.zeros((res.shape[0] * 5, W + 1), dtype=np.int64)
        for i in range(res.shape[0]):
            for t in range(5):
                acc = np.zeros(W + 1, dtype=np.int64)
                for j in range(W + 1):
                    acc[j:] = (acc[j:] + res[i, j] * fac[t, : W + 1 - j]) % P
                new[i * 5 + t] = acc
        res = new
    return (A @ res.T) % P   # 625 x 3125; overflow: 25 * 2^56 < 2^63


def digits(t_a, t_b):
    return list(T5[t_a]) + list(T5b[t_b])



def key(x):
    x %= 125
    return (x % 5, (x // 5) % 5, x // 25)


def canon(v, M):
    """b ordinato per chiave 5-adica (cifre basse prima) sulle cifre di livello M; prima coordinata ≢ 0 (mod 5) = 1 (mod M)."""
    nd = {5: 1, 25: 2, 125: 3}[M]
    ks = [key(x)[:nd] for x in v[4:]]
    if any(ks[r] > ks[r + 1] for r in range(4)):
        return False
    for x in v:
        if x % 5:
            return x % M == 1
    return False


t0 = time.time()
L5 = table([0] * 9, P1, G1)   # T(25 x)
Z5 = [digits(a, b) for a, b in np.argwhere(L5 == 0)]
Z5c = [x for x in Z5 if canon(x, 5)]
print(f"livello 5: {len(Z5)} zeri su 5^9, {len(Z5c)} canonici ({time.time() - t0:.1f} s)", flush=True)
t0 = time.time()
Z25 = []
for x in Z5c:
    L = table([5 * d for d in x], P1, G1)
    for a, b in np.argwhere(L == 0):
        y = digits(a, b)
        v = [x[j] + 5 * y[j] for j in range(9)]
        if canon(v, 25):
            Z25.append(v)
print(f"livello 25: {len(Z25)} zeri canonici in F_P1 ({time.time() - t0:.1f} s)", flush=True)
rng = np.random.default_rng(1)
idx = rng.choice(len(Z25), size=min(SAMPLE, len(Z25)), replace=False)
t0 = time.time(); z1 = 0; z12 = 0; nent = 0
for q in idx:
    z = Z25[q]
    L = table(z, P1, G1)
    for a in range(625):
        for b in range(3125):
            t = digits(a, b)
            v = [(z[j] + 25 * t[j]) % 125 for j in range(9)]
            if not canon(v, 125):
                continue
            nent += 1
            if L[a, b] == 0:
                z1 += 1
                if table(v, P2, G2)[0, 0] == 0:
                    z12 += 1
dt = time.time() - t0
print(f"livello 125 su {len(idx)} zeri di livello 25: {nent} sollevamenti canonici, {z1} zeri in F_P1, {z12} anche in F_P2 "
      f"({dt:.1f} s)")
