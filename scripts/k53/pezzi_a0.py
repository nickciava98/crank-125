"""k53: prova dei pezzi di A0 (giro 53: |A0^r| = 3|B| mod 5 per r = 0..3, 'prova non scritta').
|A0^r| = (1/5)[q^N] C_r (P5)_{4-r}, N = 5K+4; E1 = E25 X, X = R^-1 - q - q^2 R (R = R(q^5)); X^5 = sum_s q^s Y_s.
(P5)_s = 5 Lambda_s / E5 (mod 25), Lambda_s = -(E25^5/E5) q^s Y_s / 5 (s != 0), C_r = c_r q^r R^(r-4) (1+2q^5R^5) E25^5/E5.
Dopo q^5 -> q: |A0^r| = [q^K] -c_r R^(r-4)(1+2qR^5) (E5^10/E1^3) Yt_{4-r}/5  e  3|B| = 3[q^K] E5^5/E1^2 (mod 5).
Basta l'identita' (mod 5)  -c_r R^(r-4)(1+2qR^5) Yt_{4-r}/5 = 3 E1/E5^5 = 3 (R^-5 - q - q^2 R^5)  (Ramanujan mod 5).
Polinomi di Laurent in (q, R): dizionari {(eq, eR): coef}."""
from collections import defaultdict
from math import factorial
X = {(0, -1): 1, (1, 0): -1, (2, 1): -1}
def pmul(a, b):
    c = defaultdict(int)
    for (e1, r1), v1 in a.items():
        for (e2, r2), v2 in b.items(): c[(e1 + e2, r1 + r2)] += v1 * v2
    return {k: v for k, v in c.items() if v}
X5 = {(0, 0): 1}
for _ in range(5): X5 = pmul(X5, X)
def Yt(s):  # parte di residuo s, scalata: q^e -> q^((e - s)/5)
    return {((e - s) // 5, r): v for (e, r), v in X5.items() if e % 5 == s}
c = [1, 1, 2, 3]
target = {(0, -5): 3, (1, 0): -3, (2, 5): -3}
ok = True
for r in range(4):
    Y = Yt(4 - r)
    assert all(v % 5 == 0 for v in Y.values()), "Y non divisibile per 5"
    Y5 = {k: v // 5 for k, v in Y.items()}
    G = {(0, r - 4): -c[r]}
    lhs = pmul(pmul(G, {(0, 0): 1, (1, 5): 2}), Y5)
    diff = defaultdict(int)
    for k, v in lhs.items(): diff[k] += v
    for k, v in target.items(): diff[k] -= v
    bad = {k: v % 5 for k, v in diff.items() if v % 5}
    print(f"r={r}: Yt_{4-r}/5 = {dict(sorted(Y5.items()))}; differenza mod 5: {bad if bad else 'nulla'}")
    ok &= not bad
print("identita' per r = 0..3:", ok)
