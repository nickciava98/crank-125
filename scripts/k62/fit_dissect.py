"""k62: 5-dissezione di A_α (nuclei con carattere ω^{α Σ i² c_i}) contro le componenti di C = E5^5/E1:
A_r(q) =? (E5^5/E1)·(x_r R^{r-4} + y_r q R^{r+1}), R = R(q) Rogers–Ramanujan (prodotto). Minimi quadrati e residuo."""
import cmath, sys
import numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
L = 90; NN = 5*L + 4
w = cmath.exp(2j*cmath.pi/5)
def mul(a, b):
    c = np.zeros(L+1, complex)
    for i in range(L+1):
        if a[i] != 0: c[i:] += a[i]*b[:L+1-i]
    return c
def inv(a):
    b = np.zeros(L+1, complex); b[0] = 1/a[0]
    for n in range(1, L+1): b[n] = -np.dot(a[1:n+1], b[n-1::-1][:n])/a[0]
    return b
def eul(s):
    e = np.zeros(L+1, complex); e[0] = 1
    for k in range(s, L+1, s):
        e[k:] = e[k:] - e[:L+1-k].copy()
    return e
num = np.zeros(L+1, complex); num[0] = 1; den = num.copy()
for n in range(1, L+2):
    for e_, tgt in ((1, 0), (4, 0), (2, 1), (3, 1)):
        k = 5*n - e_
        if k > L: continue
        f = np.zeros(L+1, complex); f[0] = 1; f[k] = -1
        if tgt == 0: num = mul(num, f)
        else: den = mul(den, f)
Rs = mul(num, inv(den)); Ri = inv(Rs)
def Rp(k):
    r = np.zeros(L+1, complex); r[0] = 1
    for _ in range(abs(k)): r = mul(r, Rs if k > 0 else Ri)
    return r
E1 = eul(1); E5 = eul(5)
C = mul(mul(mul(mul(mul(E5, E5), E5), E5), E5), inv(E1))
qs = np.zeros(L+1, complex); qs[1] = 1
for al in (1, 2):
    A = np.zeros(NN+1, complex)
    for s, c in cores_upto(5, NN): A[s] += w**(al*sum(i*i*c[i] for i in range(5)) % 5)
    for r in range(4):
        Ar = A[r::5][:L+1]
        b1 = mul(C, Rp(r-4)); b2 = mul(C, mul(qs, Rp(r+1)))
        M = np.stack([b1, b2], 1)
        sol, res, *_ = np.linalg.lstsq(M, Ar, rcond=None)
        err = np.abs(M @ sol - Ar).max()
        print(f"α={al} r={r}: x={sol[0]:.6f} y={sol[1]:.6f} errore max {err:.2e}")
