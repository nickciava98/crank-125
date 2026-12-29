"""Piece j = 0 of Proposition T_7: G(q) = sum_K a7(49K-2)/49 q^K (mod 7); study G/E and G*E^k mod 7.
Usage: python3 t7_piece0.py L   (K <= L)"""
import sys
import numpy as np
L = int(sys.argv[1]); NN = 49*L
MOD = 7**4
pl = [0]*(NN+1); pl[0] = 1
pent = []; k = 1
while True:
    g1, g2 = k*(3*k-1)//2, k*(3*k+1)//2
    if g1 > NN: break
    s = 1 if k % 2 else -1; pent += [(g1, s), (g2, s)]; k += 1
for n in range(1, NN+1):
    acc = 0
    for g, s in pent:
        if g > n: break
        acc += s*pl[n-g]
    pl[n] = acc % MOD
E7 = np.zeros(NN+1, dtype=np.int64); E7[0] = 1
for _ in range(7):
    for kk in range(7, NN+1, 7): E7[kk:] = (E7[kk:] - E7[:NN+1-kk]) % MOD
a = np.convolve(np.array(pl, dtype=np.int64), E7)[:NN+1] % MOD
G = [0] + [int(a[49*K-2]) // 49 % 7 if a[49*K-2] % 49 == 0 else None for K in range(1, L+1)]
assert None not in G
def euler(L, e):  # E(q)^e mod 7 as list
    s = [1] + [0]*L
    for _ in range(abs(e)):
        for kk in range(1, L+1):
            if e > 0:
                for i in range(L, kk-1, -1): s[i] = (s[i] - s[i-kk]) % 7
            else:
                for i in range(kk, L+1): s[i] = (s[i] + s[i-kk]) % 7
    return s
def mul(x, y):
    out = [0]*(L+1)
    for i, u in enumerate(x):
        if u:
            for j in range(L+1-i): out[i+j] = (out[i+j] + u*y[j]) % 7
    return out
print("G mod 7, K = 0..30:", G[:31])
GE = mul(G, euler(L, -1))
print("[q^M] G/E mod 7 at M = 47 mod 49:", [GE[M] for M in range(47, L+1, 49)])
for e in range(-14, 15):
    h = mul(G, euler(L, e))
    nz = [i for i, c in enumerate(h) if c]
    print(f"G*E^{e}: nonzero {len(nz)} of {L+1}; first {nz[:12]}; residues mod 7 of support {sorted(set(i % 7 for i in nz))}")
