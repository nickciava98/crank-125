"""Second check of the Lean statements of Pi/PropR.lean (giro 77, 17/12/2026).
(a) lemmaK_dissect: sum_b Tk a b (from the Lean definition kz: n, m >= 0 with +, n, m < 0 with -)
    equals sum_{s=1..4} q^s bK(a,s)(q^5), exact integers up to q^N.
(b) propR and propR_closed: sum_r c_r E5^3 GH_r F B_{4-r} = K E5^5 F and F = E1 (G(x^5) + (z+z^-1) x H(x^5)),
    exactly in F_P (two primes P = 1 mod 5), z a primitive 5th root of unity, psi1, psi2 fixed residues, up to x^M.
(c) lemmaK_Bser: B_j from its definition, sum_{5 not | t} (sum_{k | t} psi(k mod 5)) q^t with psi odd, equals
    sum_s q^s (psi1 bK(1,s) + psi2 bK(2,s))(q^5), exactly in F_P up to q^N.
propR_vanish holds for every K and z, so it has no negative control; the check counts the nonzero coefficients at
n = 0, 1 (mod 5) to show that the statement is not vacuous.
Negative controls: sign of bK(2,3) flipped; (psi1 -+ psi2) exchanged in K and z^2 + z^3 in place of z + z^-1."""
import sys

N = 400
def mul(a, b, n):
    c = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n - i]):
                c[i + j] += x * y
    return c
def inv(a, n):
    b = [0] * n; b[0] = 1 / a[0] if isinstance(a[0], complex) else 1
    assert a[0] in (1, 1.0, complex(1))
    b[0] = 1
    for k in range(1, n):
        b[k] = -sum(a[i] * b[k - i] for i in range(1, k + 1))
    return b
def prod_factors(exps, n):
    p = [0] * n; p[0] = 1
    for e in exps:
        if e < n:
            q = p[:]
            for i in range(e, n):
                q[i] -= p[i - e]
            p = q
    return p
def expand(a, k, n):
    c = [0] * n
    for i, x in enumerate(a):
        if i * k < n:
            c[i * k] = x
    return c

def Tk(a, b, n):
    t = [0] * n
    for nn in range(0, n):
        for m in range(0, n):
            e = (a + 5 * nn) * (b + 5 * m)
            if e >= n:
                break
            t[e] += 1
    for nn in range(-1, -n, -1):
        if (a + 5 * nn) * (b + 5 * (-1)) >= n and nn < -2:
            pass
        for m in range(-1, -n, -1):
            e = (a + 5 * nn) * (b + 5 * m)
            if e >= n:
                break
            t[e] -= 1
        if (a + 5 * nn) * (b - 5) >= n:
            break
    return t

def series(n):
    E1 = prod_factors([k for k in range(1, n)], n)
    E5 = prod_factors([5 * k for k in range(1, n)], n)
    G = inv(prod_factors([e for k in range(n) for e in (1 + 5 * k, 4 + 5 * k)], n), n)
    H = inv(prod_factors([e for k in range(n) for e in (2 + 5 * k, 3 + 5 * k)], n), n)
    g = inv(G, n); h = inv(H, n)
    return E1, E5, G, H, g, h

def bK(a, s, S, n, flip=False):
    E1, E5, G, H, g, h = S
    E2 = mul(E5, E5, n)
    tab = {(1, 1): mul(mul(E2, mul(G, G, n), n), h, n), (1, 2): mul(E2, G, n), (1, 3): mul(E2, H, n),
           (2, 2): mul(E2, G, n), (2, 3): [-x for x in mul(E2, H, n)], (2, 4): mul(mul(E2, mul(H, H, n), n), g, n)}
    v = tab.get((a, s), [0] * n)
    if flip and (a, s) == (2, 3):
        v = [-x for x in v]
    return v

def check_a(flip):
    n5 = N // 5 + 2
    S = series(n5)
    bad = 0
    for a in (1, 2):
        lhs = [0] * N
        for b in range(1, 5):
            lhs = [x + y for x, y in zip(lhs, Tk(a, b, N))]
        rhs = [0] * N
        for s in range(1, 5):
            e = expand(bK(a, s, S, n5, flip), 5, N)
            for i in range(N - s):
                rhs[i + s] += e[i]
        bad += sum(1 for x, y in zip(lhs, rhs) if x != y)
    return bad

M = 200
PRIMES = (1000000021, 998244353 if False else 1000000531)
def check_b(alpha, swap, P):
    # exact arithmetic in F_P, P = 1 (mod 5), z a primitive 5th root of unity in F_P
    assert P % 5 == 1
    w = next(pow(t, (P - 1) // 5, P) for t in range(2, P) if pow(t, (P - 1) // 5, P) != 1)
    z = pow(w, alpha, P)
    md = lambda v: [x % P for x in v]
    S = [md(x) for x in series(M)]
    E1, E5, G, H, g, h = S
    mm = lambda a, b: md(mul(a, b, M))
    c = [1, pow(z, 4, P), 1 + z, -(1 + pow(z, 4, P))]
    p1, p2 = 123457, 987651
    D2 = [1] + [0] * (M - 1)
    for k in range(1, M):
        for u in (z, pow(z, 4, P)):
            q = D2[:]
            for i in range(k, M):
                q[i] = (q[i] - u * D2[i - k]) % P
            D2 = q
    iD = [1] + [0] * (M - 1)
    for k in range(1, M):
        iD[k] = -sum(D2[i] * iD[k - i] for i in range(1, k + 1)) % P
    F = mm(E1, iD)
    GH = {0: mm(G, mm(h, h)), 1: h, 2: g, 3: mm(mm(g, g), H)}
    E3 = mm(E5, mm(E5, E5))
    lhs = [0] * M
    for r in range(4):
        B = md([p1 * x + p2 * y for x, y in zip(bK(1, 4 - r, S, M), bK(2, 4 - r, S, M))])
        t = mm(mm(mm(E3, GH[r]), F), B)
        lhs = [(u + c[r] * v) % P for u, v in zip(lhs, t)]
    K = (p2 * c[0] + (p1 - p2) * c[1] + (p1 + p2) * c[2] + p1 * c[3]) % P
    if swap:  # negative control: (psi1 - psi2) and (psi1 + psi2) exchanged in K, z^2 + z^3 in place of z + z^4
        K = (p2 * c[0] + (p1 + p2) * c[1] + (p1 - p2) * c[2] + p1 * c[3]) % P
    E55 = mm(E3, mm(E5, E5))
    rhs = [K * v % P for v in mm(E55, F)]
    bad1 = sum(1 for u, v in zip(lhs, rhs) if (u - v) % P)
    G5 = expand(G, 5, M); H5 = expand(H, 5, M)
    zz = (pow(z, 2, P) + pow(z, 3, P)) if swap else (z + pow(z, 4, P))
    W = md([G5[i] + zz * (H5[i - 1] if i else 0) for i in range(M)])
    bad2 = sum(1 for u, v in zip(F, mm(E1, W)) if (u - v) % P)
    VE = [K * v % P for v in mm(E55, W)]
    bad3 = sum(1 for i in range(M) if i % 5 in (2, 3, 4) and VE[i] % P)
    nz = sum(1 for i in range(M) if i % 5 in (0, 1) and VE[i] % P)
    return bad1, bad2, bad3, nz

def check_c(P, even):
    p1, p2 = 123457, 987651
    psi = {0: 0, 1: p1, 2: p2, 3: (p2 if even else -p2), 4: -p1}
    lhs = [0] * N
    for t in range(1, N):
        if t % 5:
            lhs[t] = sum(psi[k % 5] for k in range(1, t + 1) if t % k == 0) % P
    n5 = N // 5 + 2
    S = series(n5)
    rhs = [0] * N
    for s_ in range(1, 5):
        e = expand([(p1 * x + p2 * y) for x, y in zip(bK(1, s_, S, n5), bK(2, s_, S, n5))], 5, N)
        for i in range(N - s_):
            rhs[i + s_] += e[i]
    return sum(1 for x, y in zip(lhs, rhs) if (x - y) % P)

if __name__ == "__main__":
    print("(a) lemmaK_dissect, q^0..q^%d: discordanze = %d" % (N - 1, check_a(False)))
    print("(a-neg) segno di bK(2,3) invertito: discordanze = %d" % check_a(True))
    for P in PRIMES:
        print("(c) P=%d lemmaK_Bser, q^0..q^%d: discordanze = %d" % (P, N - 1, check_c(P, False)))
        print("(c-neg) P=%d psi(3) = +psi2 (psi non dispari): discordanze = %d" % (P, check_c(P, True)))
        for al in range(1, 5):
            print("(b) P=%d alpha=%d, x^0..x^%d: propR %d, propR_closed %d, propR_vanish %d (coefficienti non nulli a n = 0, 1 mod 5: %d)" % ((P, al, M - 1) + check_b(al, False, P)))
        print("(b-neg) P=%d alpha=1, K con psi1-psi2 e psi1+psi2 scambiati, z^2+z^3 al posto di z+z^4: propR %d, propR_closed %d, propR_vanish %d (non nulli %d)" % ((P,) + check_b(1, True, P)))
