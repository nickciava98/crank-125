"""Pieces j = 3, 5, 6 of Proposition T_7 reduced to X_j(M') = [q^(M'-1)] (E^3)_(6-j) E(q^7)^2 sigma_j(q) mod 7,
sigma_j = sum_{n = j mod 7} sigma(n) q^n.  Check for which M' mod 49 / 343 it vanishes.  Usage: python3 t7_pieces356.py L"""
import sys
L = int(sys.argv[1])
P = 7
E3 = [0]*(L+1); m = 0
while m*(m+1)//2 <= L:
    E3[m*(m+1)//2] = ((-1)**m*(2*m+1)) % P; m += 1
E7 = [1] + [0]*L
for k in range(7, L+1, 7):
    for _ in range(2):
        for i in range(L, k-1, -1): E7[i] = (E7[i] - E7[i-k]) % P
sig = [0]*(L+1)
for d in range(1, L+1):
    for n in range(d, L+1, d): sig[n] += d
def mul(x, y):
    out = [0]*(L+1)
    for i, u in enumerate(x):
        if u:
            for j in range(L+1-i): out[i+j] = (out[i+j] + u*y[j]) % P
    return out
for j in (3, 5, 6):
    r = 6 - j
    E3r = [c if i % 7 == r else 0 for i, c in enumerate(E3)]
    sj = [sig[n] % P if n % 7 == j else 0 for n in range(L+1)]
    X = mul(mul(E3r, E7), sj)
    for mod in (49, 343):
        bad = sorted({(Mp % mod) for Mp in range(1, L+1) if X[Mp-1]})
        print(f"j={j} mod {mod}: residues of M' with X != 0: {len(bad)} of {mod}; 35 in it: {35 in bad}; 329 in it: {329 in bad}")
# control against the direct counts (propT_343_out): piece_j / 49 mod 7 at n = 243, 586, 1272, 2644, 929, 2301
direct = {243: 2, 586: 1, 1272: 3, 2644: 3, 929: 0, 1615: 0, 1958: 0, 2301: 0}
for j in (3, 5, 6):
    r = 6 - j
    E3r = [c if i % 7 == r else 0 for i, c in enumerate(E3)]
    sj = [sig[n] % P if n % 7 == j else 0 for n in range(L+1)]
    X = mul(mul(E3r, E7), sj)
    got = {n: (pow(j, -1, 7)*X[(n+2)//7 - 1]) % 7 for n in direct}
    print(f"j={j}: formula {got}  direct {direct}  agree: {got == direct}")
# are the three normalized pieces equal for every M'?
Y = {}
for j in (3, 5, 6):
    r = 6 - j
    E3r = [c if i % 7 == r else 0 for i, c in enumerate(E3)]
    sj = [sig[n] % P if n % 7 == j else 0 for n in range(L+1)]
    X = mul(mul(E3r, E7), sj)
    Y[j] = [(pow(j, -1, 7)*x) % 7 for x in X]
diff = [Mp for Mp in range(1, L+1) if not (Y[3][Mp-1] == Y[5][Mp-1] == Y[6][Mp-1])]
print("M' <=", L, "with the three normalized pieces not all equal:", len(diff), diff[:10])
print("support of Y3 mod 7:", sorted({(Mp) % 7 for Mp in range(1, L+1) if Y[3][Mp-1]}))
