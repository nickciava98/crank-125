"""k60: controllo in interi esatti di
  Σ|B|q^M  = x0 + 500 x1 + 25000 x2 + 390625 x3 + 1953125 x4,
  Σ|A0|q^K = 62 x0 + 6000 x1 + 171875 x2 + 1953125 x3 + 7812500 x4,
  Σ p(25K+24)/25 q^K = 63 x0 + 6500 x1 + 196875 x2 + 2343750 x3 + 9765625 x4 (Watson),
x_k = q^k E5^{6k+6}/E1^{6k+7}; |B| e |A0| dalla definizione del Teorema AB."""
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 200      # M <= L
NL = 5*L + 4
def pinv(n):
    p = [0]*(n+1); p[0] = 1
    for k in range(1, n+1):
        for m in range(k, n+1): p[m] += p[m-k]
    return p
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(n+1-i): c[i+j] += x*b[j]
    return c
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
def pw(a, k, n):
    r = [1]+[0]*n
    for _ in range(k): r = mul(r, a, n)
    return r
P = pinv(NL); E5 = eul(NL, 5)
C = mul(P, pw(E5, 5, NL), NL)
P5 = pw(P, 5, NL)
A0 = [sum(C[N-w]*P5[w] for w in range(N+1) if w % 5)//5 for N in range(4, NL+1, 5)]  # N = 5K+4
B = mul(C[:L+1], [P5[5*j] for j in range(L+1)], L)
pn = pinv(25*L+24)
# x_k a livello L
Pl = pinv(L); E1l = eul(L); E5l = eul(L, 5)
x = []
for k in range(5):
    s = mul(pw(E5l, 6*k+6, L), pw(Pl, 6*k+7, L), L)
    x.append([0]*k + s[:L+1-k])
cB = [1, 500, 25000, 390625, 1953125]; cA = [62, 6000, 171875, 1953125, 7812500]; cW = [63, 6500, 196875, 2343750, 9765625]
f = lambda c, M: sum(c[k]*x[k][M] for k in range(5))
eB = sum(1 for M in range(L+1) if f(cB, M) != B[M])
eA = sum(1 for M in range(L+1) if f(cA, M) != A0[M])
eW = sum(1 for M in range(L+1) if f(cW, M)*25 != pn[25*M+24])
print(f"M <= {L}: discordanze |B| {eB}, |A0| {eA}, Watson {eW}; |A0|+|B| = p/25: "
      f"{sum(1 for M in range(L+1) if (A0[M]+B[M])*25 != pn[25*M+24])} discordanze")
print("esempi (M, x0, |B|, |A0|):", [(M, x[0][M], B[M], A0[M]) for M in (2, 3, 4, 8)])
