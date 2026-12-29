"""k64: B_free al livello 625. Gruppo ⟨rot, τ⟩ ≅ (Z/5)^2 su B_free = {(κ'', Q) : Q non costante}, rot = rotazione dei
componenti, τ = rotazione simultanea dei 5-quozienti dei cinque componenti (commutano). Sulla parte libera la quarta
coordinata c'è (orbite di 25, U = esponente di τ dal minimo dell'orbita). Residuo = stabilizzatore non banale:
 (a) ogni componente ha 5-quoziente costante, Q non costante: GF [C(q)P(q^25)]^5 − C(q^5)P(q^125) in |Q|;
 (b) torcimento rot^s τ (s ≠ 0): Q_i = τ^{i s'} Q_0, Q_0 non τ-fisso: GF 4·(P(q^5) − C(q^5)P(q^125)).
Conteggi in B: |κ''| + |Q|/5 = K. Uscita: residuo e parte libera mod 25 ai K ≡ 2, 3, 4 e ai bersagli 625."""
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 130
W = 5 * L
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
NP = 25*L + 24
p = pinv(NP)
P = p[:W+1]; E5 = eul(W, 5)
C = P[:]
for _ in range(5): C = mul(C, E5, W)
CP = mul(C, scale(P, 25, W), W)                         # partizioni con quoziente costante
A = [1]+[0]*W
for _ in range(5): A = mul(A, CP, W)
const = mul(scale(C, 5, W), scale(P, 125, W), W)
ResA = [a - b for a, b in zip(A, const)]
ResB = [4*(a - b) for a, b in zip(scale(P, 5, W), const)]
P5 = [1]+[0]*W
for _ in range(5): P5 = mul(P5, P, W)
Qfree = [a - b for a, b in zip(P5, scale(P, 5, W))]     # 5-uple non costanti
def inB(G):      # [q^K] Σ C(κ'') · G(|Q|), |Q| = 5 j
    g = [G[5*j] for j in range(L+1)]
    return mul(C[:L+1], g, L)
Bf, Ra, Rb = inB(Qfree), inB(ResA), inB(ResB)
print("K n [625] | B_free | residuo (a) (b) | parte libera (Z/5)^2  — mod 25 (/5 per cella)")
for K in range(L+1):
    if K % 5 not in (2, 3, 4): continue
    n = 25*K + 24
    mark = "*" if p[n] % 625 == 0 else " "
    fr = Bf[K] - Ra[K] - Rb[K]
    assert Bf[K] % 5 == 0 and Ra[K] % 5 == 0 and Rb[K] % 5 == 0 and fr % 25 == 0
    print(f"{K:3d} {n:5d} {mark} {Bf[K] % 25:2d} | {Ra[K] % 25:2d} {Rb[K] % 25:2d} | {fr % 25:2d}")
