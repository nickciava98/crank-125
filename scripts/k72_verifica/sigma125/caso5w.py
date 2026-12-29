"""Riga 16: controllo indipendente (dalle formule dell'articolo, §Cores e prova di Prop. Sigma) dell'affermazione finita
usata da Φ sul pezzo 5 | w: sui 5-nuclei κ di taglia ≡ 24 (mod 25) la cella di Garvan (c1, r2 − r3) è una funzione
biiettiva di (crank κ, crank γκ), γ = θ_i^{-1} sui nuclei di crank 3i. Tutto dipende dalle cariche n modulo 125:
si enumerano tutte le classi n mod 125 (n1..n4 liberi, n0 = −Σ) e si conta.
r_k = (|κ| + Σ_q ε(q−k) n_q)/5 con ε = (2,1,0,−1,−2), c1 = 2r1 − r2 + r3 − 2r4, crank = 4n0 + n1 + n3 + 4n4."""
import numpy as np
from fractions import Fraction
TH = [  # theta_i: coefficients of (m1..m4) and constant, coordinates n0..n4 (article.tex §Cores)
 [((1,2,0,2),1),((-1,-1,1,1),1),((2,1,2,0),0),((0,-2,-2,-1),-1),((-2,0,-1,-2),-1)],
 [((2,0,1,2),1),((0,-1,-2,-2),-1),((-2,-2,0,-1),0),((1,2,2,0),0),((-1,1,-1,1),0)],
 [((1,-1,1,-1),0),((0,2,2,1),1),((-1,0,-2,-2),-1),((-2,-2,-1,0),0),((2,1,0,2),0)],
 [((-2,-1,0,-2),0),((-1,-2,-2,0),0),((0,2,1,2),1),((1,1,-1,-1),-1),((2,0,2,1),0)],
 [((-2,0,-2,-1),0),((2,2,1,0),0),((1,-1,-1,1),0),((0,1,2,2),1),((-1,-2,0,-2),-1)]]
def mat(i):  # n1..n4 = A m + b
    A = np.array([TH[i][q][0] for q in range(1, 5)], dtype=np.int64); b = np.array([TH[i][q][1] for q in range(1, 5)], dtype=np.int64)
    return A, b
def adjdet(A):
    import itertools
    from fractions import Fraction as F
    M = [[F(int(x)) for x in r] for r in A]
    # inverse by Gauss
    n = 4; I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[p] = M[p], M[c]; I[c], I[p] = I[p], I[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]; I[c] = [x / pv for x in I[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]; I[r] = [a - f * b for a, b in zip(I[r], I[c])]
    den = 1
    for r in I:
        for x in r: den = den * x.denominator // np.gcd(den, x.denominator)
    return np.array([[int(x * den) for x in r] for r in I], dtype=np.int64), den
INV = []
for i in range(5):
    A, b = mat(i); Ai, den = adjdet(A); INV.append((Ai, den, b))
print("denominatori di θ_i^{-1}:", [d for _, d, _ in INV])
r = np.arange(125, dtype=np.int64)
n1, n2, n3 = np.meshgrid(r, r, r, indexing='ij'); n1 = n1.ravel(); n2 = n2.ravel(); n3 = n3.ravel()
table = {}; total = 0; bad_int = 0
for v4 in range(125):
    n4 = np.full_like(n1, v4); n0 = -(n1 + n2 + n3 + n4)
    N = [n0, n1, n2, n3, n4]
    size = (5 * sum(x * x for x in N)) // 2 + n1 + 2 * n2 + 3 * n3 + 4 * n4   # |κ| (Σn² even since Σn = 0)
    sel = (size % 25) == 24
    if not sel.any(): continue
    N = [x[sel] for x in N]; sz = size[sel]
    eps = [2, 1, 0, -1, -2]
    rk = [(sz + sum(eps[(q - k) % 5] * N[q] for q in range(5))) for k in range(5)]
    assert all((x % 5 == 0).all() for x in rk)
    rk = [x // 5 for x in rk]
    c1 = (2 * rk[1] - rk[2] + rk[3] - 2 * rk[4]) % 5; c2 = (rk[2] - rk[3]) % 5
    cr = (4 * N[0] + N[1] + N[3] + 4 * N[4]) % 5
    i = (2 * cr) % 5
    crg = np.empty_like(cr)
    for ii in range(5):
        s = i == ii
        Ai, den, b = INV[ii]
        X = np.stack([N[1][s] - b[0], N[2][s] - b[1], N[3][s] - b[2], N[4][s] - b[3]])
        Y = Ai @ X
        bad_int += int((Y % den != 0).any(axis=0).sum())
        m = Y // den; m0 = -m.sum(axis=0)
        crg[s] = (4 * m0 + m[0] + m[2] + 4 * m[3]) % 5
    key = cr * 5 + crg; cell = c1 * 5 + c2
    for k in range(25):
        vals = np.unique(cell[key == k])
        table.setdefault(k, set()).update(vals.tolist())
    total += int(sel.sum())
print(f"classi n mod 125 con |κ| ≡ 24 (mod 25): {total}; γκ non intero: {bad_int}")
ok_fun = all(len(v) == 1 for v in table.values()); img = sorted(next(iter(v)) for v in table.values())
print("(crank κ, crank γκ) -> cella è una funzione:", ok_fun, "; biiettiva sulle 25 celle:", ok_fun and img == list(range(25)))
for k in range(25): print(f"  ({k//5},{k%5}) -> cella {[(x//5, x%5) for x in sorted(table[k])]}")
