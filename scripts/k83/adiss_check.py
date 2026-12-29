"""Controllo numerico dell'enunciato di Pi.adiss (lean-pi/Pi/Adiss.lean), con le definizioni del Lean.

LHS(N) = somma di zeta^(quad c mod 5) sugli n-vettori c = (c1..c4) con 4*size2(c)+8 = N e lin(c) = r mod 5.
RHS(N) = cA(r) * [X^N] X^(8(r+1)) * D_r(X^40),  D_r = E(x^5)^3 G^(1-r) H^(r-2) F(zeta, x),
F = (x;x)/((zeta x;x)(zeta^-1 x;x)).  Aritmetica esatta in Z[C5]; uguaglianza in Z[zeta] = differenza
multipla di 1+zeta+...+zeta^4 (cinque coordinate uguali).  Controllo negativo: costanti sbagliate.
"""
import itertools, sys

M = int(sys.argv[1]) if len(sys.argv) > 1 else 30   # ordine in x
Z0 = (0, 0, 0, 0, 0)

def gadd(a, b): return tuple(x + y for x, y in zip(a, b))
def gmul(a, b):
    c = [0] * 5
    for i in range(5):
        if a[i]:
            for j in range(5):
                c[(i + j) % 5] += a[i] * b[j]
    return tuple(c)
def gneg(a): return tuple(-x for x in a)
def z(k, c=1):
    t = [0] * 5; t[k % 5] = c; return tuple(t)
def eq_cyc(a, b):
    d = [x - y for x, y in zip(a, b)]
    return all(x == d[0] for x in d)

def smul(A, B):
    C = [Z0] * (M + 1)
    for i, a in enumerate(A):
        if a == Z0: continue
        for j in range(M + 1 - i):
            if B[j] != Z0:
                C[i + j] = gadd(C[i + j], gmul(a, B[j]))
    return C
def sinv(A):
    assert A[0] == z(0)
    B = [Z0] * (M + 1); B[0] = z(0)
    for n in range(1, M + 1):
        s = Z0
        for k in range(1, n + 1):
            if A[k] != Z0:
                s = gadd(s, gmul(A[k], B[n - k]))
        B[n] = gneg(s)
    return B
def one(): S = [Z0] * (M + 1); S[0] = z(0); return S
def factor(e, w=0):            # 1 - zeta^w x^e
    S = one()
    if e <= M: S[e] = gadd(S[e], z(w, -1))
    return S
def prod(fs):
    S = one()
    for f in fs: S = smul(S, f)
    return S
def spow(S, k):
    R = one()
    for _ in range(k): R = smul(R, S)
    return R

E1 = prod(factor(n) for n in range(1, M + 1))
E5 = prod(factor(5 * n) for n in range(1, M // 5 + 1))
Ginv = prod(factor(n) for n in range(1, M + 1) if n % 5 in (1, 4))
Hinv = prod(factor(n) for n in range(1, M + 1) if n % 5 in (2, 3))
G, H = sinv(Ginv), sinv(Hinv)

def F(a):  # zeta = omega^a
    D2 = prod([factor(n, a) for n in range(1, M + 1)] + [factor(n, -a) for n in range(1, M + 1)])
    return smul(E1, sinv(D2))

GH = {0: smul(G, spow(Hinv, 2)), 1: Hinv, 2: Ginv, 3: smul(spow(Ginv, 2), H)}
def cA(a, r):
    return {0: z(0), 1: z(4 * a), 2: gadd(z(0), z(a)), 3: gneg(gadd(z(0), z(4 * a)))}[r]
def cA_bad(a, r):   # controllo negativo: c_{a,2} = 1 + zeta^-1, c_{a,3} = -(1 + zeta)
    return {0: z(0), 1: z(4 * a), 2: gadd(z(0), z(4 * a)), 3: gneg(gadd(z(0), z(a)))}[r]

# LHS: enumerazione degli n-vettori
def size2(c):
    c1, c2, c3, c4 = c
    return 5 * ((c1 + c2 + c3 + c4) ** 2 + c1 ** 2 + c2 ** 2 + c3 ** 2 + c4 ** 2) + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4)
B = 2
while 5 * B * B - 20 * B <= 2 * (5 * M + 4): B += 1
B += 1
# conteggi per (|kappa|, r) e quad mod 5
cnt = {}
for c in itertools.product(range(-B, B + 1), repeat=4):
    s = size2(c)
    if s % 2: continue
    kap = s // 2
    if kap > 5 * M + 3: continue
    lin = c[0] + 2 * c[1] + 3 * c[2] + 4 * c[3]
    quad = c[0] + 4 * c[1] + 9 * c[2] + 16 * c[3]
    r = lin % 5
    if r == 4: continue
    cnt.setdefault((kap, r), [0] * 5)[quad % 5] += 1

bad_total = 0; neg_total = 0; checked = 0; nonzero = 0
for a in range(1, 5):
    Fa = F(a)
    for r in range(4):
        D = smul(smul(spow(E5, 3), GH[r]), Fa)
        for m in range(M + 1):
            kap = 5 * m + r          # N = 8(kap+1) = 8(r+1) + 40 m
            v = cnt.get((kap, r), [0] * 5)
            L = Z0
            for q in range(5): L = gadd(L, z(a * q, v[q]))
            R = gmul(cA(a, r), D[m]); Rb = gmul(cA_bad(a, r), D[m])
            checked += 1
            if not eq_cyc(L, Z0): nonzero += 1
            if not eq_cyc(L, R): bad_total += 1
            if not eq_cyc(L, Rb): neg_total += 1
        # N non della forma 8(r+1)+40m: il lato destro e' 0 per costruzione; il sinistro e' vuoto (|kappa| = r mod 5)
print(f"M = {M}: {checked} coefficienti (alpha = 1..4, r = 0..3, m <= {M}), {nonzero} non nulli;"
      f" discordanze {bad_total}; controllo negativo (c_2, c_3 scambiati): {neg_total} discordanze")
