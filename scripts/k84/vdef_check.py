"""Second check of Pi.Vser_div (lean-pi/Pi/Vdef.lean, giro 77) from the Lean definitions, exactly in F_P.
A_alpha: coefficient n = sum of pw(z, quad m) over m in C4 with 4*size2(m)+8 = 8n+8 and lin(m) = n (mod 5)
(definition `Aser` with `coreSet`); B_j: Bser (divisor sums, psi odd); V_M = [x^{5M+4}](A B) (`Vser`);
claim: V/E = K E(x^5)^5 (G(x^5) + (z + z^4) x H(x^5)), K = p2 c0 + (p1-p2) c1 + (p1+p2) c2 + p1 c3.
Negative control: psi not odd (psi(3) = +psi2)."""
from propR_check import series, mul, expand

MM = 30                      # V up to x^MM
NA = 5 * MM + 5              # A, B up to q^NA
def size2(c1, c2, c3, c4):
    return 5 * ((c1 + c2 + c3 + c4) ** 2 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4)

def run(P, alpha, odd):
    w = next(pow(t, (P - 1) // 5, P) for t in range(2, P) if pow(t, (P - 1) // 5, P) != 1)
    z = pow(w, alpha, P)
    B = 12
    A = [0] * NA
    for c1 in range(-B, B + 1):
        for c2 in range(-B, B + 1):
            for c3 in range(-B, B + 1):
                for c4 in range(-B, B + 1):
                    s2 = size2(c1, c2, c3, c4)
                    if s2 % 2 or s2 < 0 or s2 // 2 >= NA:
                        continue
                    n = s2 // 2
                    lin = c1 + 2 * c2 + 3 * c3 + 4 * c4
                    if (lin - n) % 5:
                        continue
                    quad = c1 + 4 * c2 + 9 * c3 + 16 * c4
                    A[n] = (A[n] + pow(z, quad % 5, P)) % P
    p1, p2 = 123457, 987651
    psi = {1: p1, 2: p2, 3: (-p2 if odd else p2), 4: -p1}
    Bq = [0] * NA
    for t in range(1, NA):
        if t % 5:
            Bq[t] = sum(psi[k % 5] for k in range(1, t + 1) if t % k == 0) % P
    AB = mul(A, Bq, NA)
    V = [AB[5 * M + 4] % P for M in range(MM)]
    E1, E5, G, H, g, h = [[x % P for x in v] for v in series(MM)]
    iE = [1] + [0] * (MM - 1)
    for k in range(1, MM):
        iE[k] = -sum(E1[i] * iE[k - i] for i in range(1, k + 1)) % P
    VE = [x % P for x in mul(V, iE, MM)]
    c = [1, pow(z, 4, P), 1 + z, -(1 + pow(z, 4, P))]
    K = (p2 * c[0] + (p1 - p2) * c[1] + (p1 + p2) * c[2] + p1 * c[3]) % P
    E55 = [x % P for x in mul(mul(E5, mul(E5, E5, MM), MM), mul(E5, E5, MM), MM)]
    G5, H5 = expand(G, 5, MM), expand(H, 5, MM)
    W = [(G5[i] + (z + pow(z, 4, P)) * (H5[i - 1] if i else 0)) % P for i in range(MM)]
    rhs = [K * x % P for x in mul(E55, W, MM)]
    bad = sum(1 for x, y in zip(VE, rhs) if (x - y) % P)
    nz = sum(1 for x in VE if x % P)
    return bad, nz

def box_ok(B):
    # the enumeration box |c_i| <= B contains every vector with |kappa| < NA: scan the box of side B + 6 and check that
    # no vector with |kappa| < NA has a coordinate beyond B (|kappa| + 1 >= (5/2)(|c_i| - 0.4)^2 bounds the rest)
    R = B + 6
    for c1 in range(-R, R + 1):
        for c2 in range(-R, R + 1):
            for c3 in range(-R, R + 1):
                for c4 in range(-R, R + 1):
                    s2 = size2(c1, c2, c3, c4)
                    if 0 <= s2 < 2 * NA and max(abs(c1), abs(c2), abs(c3), abs(c4)) > B:
                        return False
    return True

print("scatola |c_i| <= 12 completa per |kappa| < %d: %s" % (NA, box_ok(12)))

for P in (1000000021, 1000000531):
    for al in range(1, 5):
        print("(d) P=%d alpha=%d, V/E fino a x^%d dalle definizioni: discordanze %d (coefficienti non nulli %d)" % ((P, al, MM - 1) + run(P, al, True)))
    print("(d-neg) P=%d alpha=1, psi non dispari: discordanze %d (non nulli %d)" % ((P,) + run(P, 1, False)))

def check_e(P, alpha, j, MMe=8, wrong=False):
    # Pi.VserJ_coeff: [x^M] V from the tuples (c, k | t, necklace m with k parts), necklaces enumerated directly
    w = next(pow(t, (P - 1) // 5, P) for t in range(2, P) if pow(t, (P - 1) // 5, P) != 1)
    z, xi = pow(w, alpha, P), pow(w, j, P)
    from itertools import product
    def necks(k):
        out = []
        for m in product(range(k + 1), repeat=5):
            if sum(m) == k and min(m) == 0 and sum(i * m[i] for i in range(5)) % 5 == 0:
                out.append(m)
        return out
    NS = {}
    Bb = 12
    Acoef = {}
    for c1 in range(-Bb, Bb + 1):
        for c2 in range(-Bb, Bb + 1):
            for c3 in range(-Bb, Bb + 1):
                for c4 in range(-Bb, Bb + 1):
                    s2 = size2(c1, c2, c3, c4)
                    if s2 % 2 or s2 < 0 or s2 // 2 > 5 * MMe + 4:
                        continue
                    n = s2 // 2
                    if (c1 + 2 * c2 + 3 * c3 + 4 * c4 - n) % 5:
                        continue
                    Acoef.setdefault(n, []).append(c1 + 4 * c2 + 9 * c3 + 16 * c4)
    bad = 0
    for M in range(MMe):
        lhs = 0
        for n in range(5 * M + 5):
            t = 5 * M + 4 - n
            if t % 5 == 0:
                continue
            for qd in Acoef.get(n, []):
                for k in range(1, t + 1):
                    if t % k:
                        continue
                    if k not in NS:
                        NS[k] = necks(k)
                    for m in NS[k]:
                        wb = sum(i * i * m[i] for i in range(5)) % 5
                        lhs += pow(z, qd % 5, P) * pow(xi, wb, P)
        # right side: V_M with psi_1 = 1, psi_2 = 1 + xi^2 + xi^3 (the article's values)
        A = [0] * (5 * M + 5)
        for n, qs in Acoef.items():
            if n < 5 * M + 5:
                A[n] = sum(pow(z, q % 5, P) for q in qs) % P
        p2 = ((1 + xi + pow(xi, 4, P)) if wrong else (1 + xi * xi + pow(xi, 3, P))) % P
        psi = {1: 1, 2: p2, 3: -p2, 4: -1}
        Bq = [0] * (5 * M + 5)
        for t in range(1, 5 * M + 5):
            if t % 5:
                Bq[t] = sum(psi[k % 5] for k in range(1, t + 1) if t % k == 0)
        VM = sum(A[n] * Bq[5 * M + 4 - n] for n in range(5 * M + 5)) % P
        bad += (lhs - VM) % P != 0
    return bad

for (al, j) in ((1, 1), (2, 3), (4, 2)):
    print("(e) P=1000000021 alpha=%d j=%d: [x^M]V dalle collane enumerate = V con psi_j dell'articolo, M < 8: discordanze %d" % (al, j, check_e(1000000021, al, j)))
print("(e-neg) P=1000000021 alpha=1 j=1, psi_2 = 1 + xi + xi^4 (sbagliato): discordanze %d" % check_e(1000000021, 1, 1, wrong=True))
