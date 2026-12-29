"""Riga 16 (d), secondo modo: coefficienti razionali dei fattori del passo modulare di C125, scritti dalle definizioni.
A^(u)(s) = #{5-nuclei c (Σc=0): |κ(c)| = (5/2)Σc² + Σ i c_i = s, Q(c) = Σ i² c_i ≡ u}, u = 0..4;
Bre(t) = Σ_{k|t} ε1(k), Bim(t) = Σ_{k|t} ε2(k) per 5∤t (0 se 5|t), ε1 = (1,0,0,-1) e ε2 = (0,1,-1,0) su k ≡ 1,2,3,4;
qC = q·Σ a5(s) q^s. G_{u,ε} = U5(q A^(u) · B_ε) · qC e la sua proiezione sugli esponenti ≡ 0,1,4 mod 5.
Scrive file gp con i vettori dei coefficienti q^0..q^L."""
import sys, numpy as np
L = int(sys.argv[1]); X = 5 * L + 10
R = int((2 * X / 5) ** 0.5) + 3
r = np.arange(-R, R + 1)
A = np.zeros((5, X + 1), dtype=object)
cnt = np.zeros((5, X + 1), dtype=np.int64)
c0, c1, c2 = np.meshgrid(r, r, r, indexing='ij'); c0 = c0.ravel(); c1 = c1.ravel(); c2 = c2.ravel()
for c3 in r:
    c4 = -(c0 + c1 + c2 + c3)
    s2 = 5 * (c0**2 + c1**2 + c2**2 + c3**2 + c4**2) + 2 * (c1 + 2*c2 + 3*c3 + 4*c4)
    s = s2 // 2
    u = (c1 + 4*c2 + 9*c3 + 16*c4) % 5
    ok = s <= X
    np.add.at(cnt, (u[ok], s[ok]), 1)
a5 = cnt.sum(axis=0)
known = [1,1,2,3,5,2,6,5,7,5,12,6,12,6,10,11,16,7,20,15,12,12,22,10,25,12,20,18,30,10,32]
assert list(a5[:31]) == known, a5[:31]
def eps(k, which):
    m = k % 5
    return {1: (1, 0), 2: (0, 1), 3: (0, -1), 4: (-1, 0)}.get(m, (0, 0))[which]
B = np.zeros((2, X + 1), dtype=np.int64)
for t in range(1, X + 1):
    if t % 5 == 0: continue
    for k in range(1, t + 1):
        if t % k == 0:
            B[0, t] += eps(k, 0); B[1, t] += eps(k, 1)
qA = np.zeros((5, X + 2), dtype=np.int64); qA[:, 1:] = cnt
qC = np.zeros(L + 1, dtype=np.int64); qC[1:] = a5[:L]
out = open(sys.argv[2], 'w')
def gpvec(name, v): out.write(f"{name}=[{','.join(str(int(x)) for x in v)}];\n")
gpvec('qC', qC)
for u in range(5): gpvec(f'qA{u}', qA[u, :L + 1])
gpvec('Bre', B[0, :L + 1]); gpvec('Bim', B[1, :L + 1])
for u in range(5):
    for e in range(2):
        prod = np.convolve(qA[u, :5 * L + 6].astype(object), B[e, :5 * L + 6].astype(object))[:5 * L + 6]
        U = np.array([prod[5 * m] for m in range(L + 1)], dtype=object)
        G = np.convolve(U, qC.astype(object))[:L + 1]
        P = np.array([G[i] if i % 5 in (0, 1, 4) else 0 for i in range(L + 1)], dtype=object)
        gpvec(f'G{u}{e}', G); gpvec(f'P{u}{e}', P)
out.close()
print("ok", L, X, R)
