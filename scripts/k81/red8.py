# riga 7, giro 72: Lemma A ridotto a otto identita' fra serie intere (Proposizione C).
# (1) coniugazione c_i -> -c_{4-i}: conserva |k| e manda Q in 3|k| - Q (mod 5), quindi N_{r,v} = N_{r,3r-v};
# (2) con v0 = 4r: sum_v z^v N_{r,v} = z^{v0} [ (N_{v0} - N_{v0+2}) + eta (N_{v0+1} - N_{v0+2}) ], eta = z + 1/z;
# (3) le due differenze attese (EXPECT) sono esattamente +-P_H, +-P_G: esponenti confrontati con motif() sono prodotti prod (1-x^n)^{e(n)} con e periodico mod 25 (controllo fino a x^X).
import itertools, sys
import numpy as np
X = int(sys.argv[1]) if len(sys.argv) > 1 else 120
K = 5 * X + 4
B = int((2 * K / 5) ** 0.5) + 2
N = np.zeros((5, 5, X + 1), dtype=object)
bad = 0
rng = range(-B, B + 1)
for c1, c2, c3, c4 in itertools.product(rng, repeat=4):
    c = (-(c1 + c2 + c3 + c4), c1, c2, c3, c4)
    k = (5 * sum(t * t for t in c)) // 2 + sum(i * t for i, t in enumerate(c))
    if k > K:
        continue
    Q = sum(i * i * t for i, t in enumerate(c))
    cc = tuple(-c[4 - i] for i in range(5))
    kc = (5 * sum(t * t for t in cc)) // 2 + sum(i * t for i, t in enumerate(cc))
    Qc = sum(i * i * t for i, t in enumerate(cc))
    if kc != k or (Q + Qc - 3 * k) % 5:
        bad += 1
    N[k % 5, Q % 5, k // 5] += 1
print("X =", X, "(|k| <=", K, ") coniugazione: discordanze", bad)
def mul_inv_exps(s, M):
    # s = 1 + ... = prod (1-x^n)^{e(n)}: x s'/s = -sum_m x^m sum_{n|m} n e(n)
    from fractions import Fraction
    s = [Fraction(int(t)) for t in s[:M + 1]]
    L = [Fraction(0)] * (M + 1)
    for m in range(1, M + 1):
        L[m] = m * s[m] - sum(L[i] * s[m - i] for i in range(1, m))
    e = [0] * (M + 1)
    for m in range(1, M + 1):
        val = -L[m] - sum(n * e[n] for n in range(1, m) if m % n == 0)
        assert val % m == 0
        e[m] = int(val / m)
    return e
def motif(r, kind, M):
    e = [0] * (M + 1)
    for n in range(1, M + 1):
        m5, m25 = n % 5, n % 25
        if m5 in (1, 4):
            e[n] = r
        elif m5 in (2, 3):
            e[n] = 3 - r
        elif m25 == 0:
            e[n] = 4
        elif m25 in (5, 20):
            e[n] = 3 if kind == "H" else 4
        else:
            e[n] = 4 if kind == "H" else 3
    return e
# attese: (differenza, tipo, potenza di x, segno)
EXPECT = {0: {"D02": ("H", 0, 1), "D12": ("G", 1, 1)}, 1: {"D02": ("H", 0, 1), "D12": ("G", 1, 1)},
          2: {"D12": ("H", 0, -1), "D01": ("G", 1, -1)}, 3: {"D12": ("H", 0, 1), "D01": ("G", 1, 1)}}
tot_ok = True
for r in range(5):
    v0 = (4 * r) % 5
    sym = all((N[r, v, :] == N[r, (3 * r - v) % 5, :]).all() for v in range(5))
    prods = []
    line = "r %d  v0 %d  N_v = N_{3r-v}: %s" % (r, v0, sym)
    for name, a, b in (("D02", v0, (v0 + 2) % 5), ("D12", (v0 + 1) % 5, (v0 + 2) % 5), ("D01", v0, (v0 + 1) % 5)):
        d = [int(t) for t in (N[r, a, :] - N[r, b, :])]
        if all(t == 0 for t in d):
            line += "  %s: 0" % name
            continue
        sh = next(i for i, t in enumerate(d) if t)
        lead = d[sh]
        s = [t // lead for t in d[sh:]]
        ok_div = all(t % lead == 0 for t in d[sh:])
        e = mul_inv_exps(s, X - sh)
        per = all(e[n] == e[n - 25] for n in range(26, len(e)))
        prods.append(name) if ok_div and per else None
        if r in EXPECT and name in EXPECT[r]:
            kind, sh0, sg0 = EXPECT[r][name]
            match = sh == sh0 and lead == sg0 and e[1:] == motif(r, kind, X - sh)[1:]
            tot_ok &= match
            line += " [atteso %sP_%s, x^%d: %s]" % ("+" if sg0 > 0 else "-", kind, sh0, "uguale" if match else "DIVERSO")
        line += "  %s: x^%d * %d * prod, e(1..25) = %s, periodico fino a x^%d: %s" % (name, sh, lead, e[1:26], X - sh, per)
    tot_ok &= sym
    print(line)
    print('   prodotti:', prods)
print("TUTTO OK" if tot_ok and bad == 0 else "DISCORDANZE")
