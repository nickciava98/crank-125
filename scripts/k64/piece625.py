"""k64 (giro 61): i pezzi di una cella di C125 al livello 625.
n = 25K + 24; cella di crank125 = |A0|/5 (parte 5∤w: F1⊔F2 per orbite, R1' per valore di L) + |B|/5 (parte 5|w).
Per n ≡ 599 (mod 625) (K ≡ 23 mod 25) 625 | p(n): si guarda quali pezzi sono separatamente ≡ 0 mod 5.
|B| = [q^K] C·U5(1/E1^5) (Teorema AB), |A0| = p(n)/25 − |B|, |R1'| come in k60/residuo_r1p.py."""
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 100
N5 = 25*L + 24
def pinv(n):
    p = [0]*(n+1); p[0] = 1
    for k in range(1, n+1):
        for m in range(k, n+1): p[m] += p[m-k]
    return p
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(min(n+1-i, len(b))): c[i+j] += x*b[j]
    return c
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
def scale(a, s, n):
    b = [0]*(n+1)
    for i, x in enumerate(a):
        if i*s > n: break
        b[i*s] = x
    return b
NL = 5*L + 4
p = pinv(N5)
P = p[:NL+1]; E5 = eul(NL, 5)
C = P[:]
for _ in range(5): C = mul(C, E5, NL)                     # 5-nuclei
# B: [q^K] C(q) * U5(1/E1^5)(q) con K = M
P5 = [1]+[0]*(5*L)
for _ in range(5): P5 = mul(P5, p, 5*L)
U = [P5[5*m] for m in range(L+1)]
B = mul(C[:L+1], U, L)
# R1'
F = [1]+[0]*NL; s = 1
while s <= NL:
    F = mul(F, scale(C, s, NL), NL); s *= 25
H = mul(C, scale(F, 5, NL), NL)
H1 = mul(C, scale(P, 5, NL), NL)       # coppia (κ', π qualunque): una taglia, torre qualunque
def onesize(K, HH):
    N = 5*K+4; tot = 0
    for n in range(1, N+1):
        for k in range(1, N//n+1):
            t = n*k
            if t % 5 == 0: continue
            tot += (k**3+5*k)//6 * HH[N-t]
    return tot
Bfix = mul(C[:L+1], P[:L+1], L)                # (κ'', R): Q costante
Bbot = mul(C[:L+1], F[:L+1], L)                # fondo del Teorema B: tutti i quozienti iterati costanti
print("K n [625|p] mod 25 dei pezzi: Bfree Blev Bbot | F1 F2 R1'  (cella: pezzo/5)")
out = []
for K in range(L+1):
    if K % 5 not in (2, 3, 4): continue
    n = 25*K + 24; pn = p[n]
    assert pn % 125 == 0
    A0 = pn//25 - B[K]; S1 = onesize(K, H1); r1 = onesize(K, H)
    pieces = [B[K]-Bfix[K], Bfix[K]-Bbot[K], Bbot[K], A0-S1, S1-r1, r1]
    assert sum(pieces) == pn//25 and all(x % 5 == 0 for x in pieces)
    mark = "*" if pn % 625 == 0 else " "
    print(f"{K:3d} {n:5d} {mark}", " ".join(f"{x % 25:2d}" for x in pieces))
# x0(M) = [q^M] E5^6/E1^7: ogni pezzo/5 ≡ c·(x0/5) (mod 5) con c che dipende solo da K mod 5?
X = [1]+[0]*L
for _ in range(6): X = mul(X, E5[:L+1], L)
for _ in range(7): X = mul(X, P[:L+1], L)
from collections import defaultdict
ratios = defaultdict(set)
for K in range(L+1):
    if K % 5 not in (2, 3, 4): continue
    n = 25*K + 24; pn = p[n]
    A0 = pn//25 - B[K]; S1 = onesize(K, H1); r1 = onesize(K, H)
    pieces = [B[K]-Bfix[K], Bfix[K]-Bbot[K], Bbot[K], A0-S1, S1-r1, r1, B[K], A0]
    assert X[K] % 5 == 0
    x = X[K]//5 % 5
    if x == 0:
        ratios[K % 5].add(("x0≡0 mod 25", tuple(v//5 % 5 for v in pieces))); continue
    ratios[K % 5].add(tuple((v//5) * pow(x, -1, 5) % 5 for v in pieces))
print("K mod 5 -> (pezzo/5)/(x0/5) mod 5 per Bfree Blev Bbot F1 F2 R1' B A0:")
for r in sorted(ratios): print(r, sorted(ratios[r], key=str))
