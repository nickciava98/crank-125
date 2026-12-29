"""Identity (star), mod 5, for j = 1..4:
   P_{4-j}(q) * Phi_j(q) = 3j * q^4 * (q^5;q^5)^4 * (q^25;q^25)^3      (mod 5)
P = 1/(q;q), Phi = sum_{N>=1} sigma_1(N) q^N, X_i = terms of X with exponent = i mod 5.  Checked up to q^L.
Usage: python3 star_check.py L"""
import sys
import numpy as np
L = int(sys.argv[1])
pl = [0]*(L+1); pl[0] = 1          # partitions mod 5, pentagonal recurrence
pent = []
k = 1
while True:
    g1, g2 = k*(3*k-1)//2, k*(3*k+1)//2
    if g1 > L: break
    sgn = 1 if k % 2 else -1
    pent.append((g1, sgn)); pent.append((g2, sgn)); k += 1
for n in range(1, L+1):
    s = 0
    for g, sg in pent:
        if g > n: break
        s += sg*pl[n-g]
    pl[n] = s % 5
P = np.array(pl, dtype=np.int64)
sig = np.zeros(L+1, dtype=np.int64)
for d in range(1, L+1): sig[d::d] += d
sig %= 5
def eta(step, power):              # (q^step; q^step)^power mod 5, as array
    E = np.zeros(L+1, dtype=np.int64); E[0] = 1
    for _ in range(power):
        for k in range(step, L+1, step):
            E[k:] = (E[k:] - E[:L+1-k]) % 5
    return E
R = np.zeros(L+1, dtype=np.int64)
F = np.convolve(eta(5, 4), eta(25, 3))[:L+1] % 5
R[4:] = F[:L-3]
ok = True
for j in range(1, 5):
    A = np.where(np.arange(L+1) % 5 == (4-j) % 5, P, 0)
    B = np.where(np.arange(L+1) % 5 == j, sig, 0)
    C = np.convolve(A, B)[:L+1] % 5
    D = (3*j*R) % 5
    bad = np.nonzero((C - D) % 5)[0]
    print("j =", j, "mismatches up to q^%d:" % L, len(bad), bad[:5], flush=True)
    ok &= len(bad) == 0
print("identity (star)", "holds" if ok else "FAILS", "up to q^%d" % L)
