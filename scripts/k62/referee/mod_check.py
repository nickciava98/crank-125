"""Referee: controllo numerico (non una prova) delle affermazioni di modularità del passo 3.
theta_a = q A_a (peso 2), g = q^2 V C (peso 5). Per gamma = [[a,b],[c,d]] si calcola
r(tau) = f(gamma tau) / ((c tau + d)^k f(tau)) in tre punti: costante di modulo 1 <=> autoforma con carattere su gamma.
Atteso: costante per c = 625, d = 1 mod 5; non costante per d != 1 mod 5 (controllo negativo)."""
import numpy as np, mpmath, sys
mpmath.mp.dps = 40
S = int(sys.argv[1]) if len(sys.argv) > 1 else 30000      # taglie dei nuclei
KM = (S - 4) // 5
w = np.exp(2j * np.pi / 5)
R = int((2 * (S + 1) / 5) ** 0.5) + 2
cnt = np.zeros((S + 1, 5), dtype=np.int64)
r = np.arange(-R, R + 1)
C3, C4 = np.meshgrid(r, r, indexing='ij'); C3 = C3.ravel(); C4 = C4.ravel()
for c1 in range(-R, R + 1):
    for c2 in range(-R, R + 1):
        c0 = -(c1 + c2 + C3 + C4)
        sz = (5 * (c0 * c0 + c1 * c1 + c2 * c2 + C3 * C3 + C4 * C4)) // 2 + c1 + 2 * c2 + 3 * C3 + 4 * C4
        u = (c1 + 4 * c2 + 4 * C3 + C4) % 5
        m = sz <= S
        np.add.at(cnt, (sz[m], u[m]), 1)
a5 = cnt.sum(1)
def Acoef(al): return cnt @ (w ** (al * np.arange(5)))
ex = {1: {0: 1}, 4: {0: -1}, 2: {0: 1, 2: 1, 3: 1}, 3: {1: 1, 4: 1}}
def Bcoef(j):
    psi = {r: sum(e * w ** (j * v) for v, e in ex[r].items()) for r in ex}
    B = np.zeros(S + 1, dtype=complex)
    for k in range(1, S + 1):
        if k % 5 == 0: continue
        t = np.arange(k, S + 1, k); t = t[t % 5 != 0]
        B[t] += psi[k % 5]
    return B
def evalser(coef, shift, tau):
    q = mpmath.exp(2j * mpmath.pi * tau)
    tot = mpmath.mpc(0); qp = q ** shift
    for c in coef:
        tot += mpmath.mpc(complex(c)) * qp; qp *= q
    return tot
def ratios(coef, shift, k, g):
    a, b, c, d = g
    out = []
    for kk in (-1, 0, 2):
        tau = -mpmath.mpf(d) / c + mpmath.mpf(kk) / (c * 300) + 1j / mpmath.mpf(c)
        gt = (a * tau + b) / (c * tau + d)
        out.append(evalser(coef, shift, gt) / ((c * tau + d) ** k * evalser(coef, shift, tau)))
    return out
def mk(d, c=625):
    a = pow(d, -1, c); b = (a * d - 1) // c
    return (a, b, c, d)
G = [mk(int(x)) for x in sys.argv[2:]] or [mk(6), mk(11), mk(126), mk(2), mk(4)]
al, j = 1, 1
TH = Acoef(al)[:min(S, 9000) + 1]
for g in G:
    r_ = ratios(TH, 1, 2, g)
    print(f"theta_{al} gamma={g} d mod 5={g[3] % 5}:", [mpmath.nstr(x, 10) for x in r_], flush=True)
A = Acoef(al); B = Bcoef(j)
AB = np.convolve(A, B)[:S + 1]
V = AB[4::5][:KM + 1]
VC = np.convolve(V, a5[:KM + 1].astype(float))[:KM + 1]
print("max |[q^K]VC| su K = 2,3,4 mod 5:", max(abs(VC[K]) for K in range(KM + 1) if K % 5 >= 2), " su K = 0,1:", max(abs(VC[K]) for K in range(KM + 1) if K % 5 < 2), flush=True)
for g in G:
    r_ = ratios(VC, 2, 5, g)
    print(f"g gamma={g} d mod 5={g[3] % 5}:", [mpmath.nstr(x, 10) for x in r_], flush=True)
