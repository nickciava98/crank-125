"""Proposition T_7, pieces 3, 5, 6: f_k = Delta * theta^(2k-1) Phi, Phi = sum sigma(n) q^n, k = 1, 2.
Claim: [q^(7m)] f_k = 0 mod 7 for all m.  By Sturm (level 1, weight <= 92) it suffices for 7m <= 7.
Also checks the equivalent statement on the pieces: residue-6 part of E^3 * theta^(2k-1) Phi.  Usage: t7_sturm.py L"""
import sys
L = int(sys.argv[1]); P = 7
sig = [0]*(L+1)
for d in range(1, L+1):
    for n in range(d, L+1, d): sig[n] += d
def euler_pow(e):
    s = [1] + [0]*L
    for k in range(1, L+1):
        for _ in range(e):
            for i in range(L, k-1, -1): s[i] = (s[i] - s[i-k]) % P
    return s
def mul(x, y):
    out = [0]*(L+1)
    for i, u in enumerate(x):
        if u:
            for j in range(L+1-i): out[i+j] = (out[i+j] + u*y[j]) % P
    return out
E24 = euler_pow(24); Delta = [0] + E24[:L]
E3 = euler_pow(3)
for k in (1, 2):
    h = [(sig[n]*pow(n, 2*k-1, P)) % P if n else 0 for n in range(L+1)]
    f = mul(Delta, h)
    bad = [m for m in range(7, L+1, 7) if f[m]]
    g = mul(E3, h)
    bad6 = [n for n in range(6, L+1, 7) if g[n]]
    print(f"k={k}: weight {12+8+8*(2*k-1)}; [q^7m] f_k != 0 for 7m <= {L}: {bad[:5]} (Sturm needs only 7m <= {(12+8+8*(2*k-1)+48)//12}); "
          f"residue-6 part of E^3 theta^{2*k-1} Phi nonzero at: {bad6[:5]}")
