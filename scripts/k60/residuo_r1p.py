"""k60: R1' = R1 dopo aver pelato π come nel Teorema B (rotazione del primo quoziente non costante): resta
π «terminale» con GF F(q) = Π_j C(q^{25^j}), cioè (κ', n, k, c, ρ0, ρ1, ...) con |κ'| + nk + 5(|ρ0| + 25|ρ1| + ...) = N.
Misure: |R1'| ≡ 2x0 mod 5, e per ogni (n, k) fissato il conteggio h = [q^{N-nk}] C(q)F(q^5) mod 5."""
L = 40
NL = 5*L+4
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
P = pinv(NL); E5 = eul(NL, 5)
C = P[:]
for _ in range(5): C = mul(C, E5, NL)
def scale(a, s, n):
    b = [0]*(n+1)
    for i, x in enumerate(a):
        if i*s > n: break
        b[i*s] = x
    return b
F = [1]+[0]*NL; s = 1
while s <= NL:
    F = mul(F, scale(C, s, NL), NL); s *= 25
H = mul(C, scale(F, 5, NL), NL)       # coppia (κ', terminale di π)
Pl = pinv(L); E5l = eul(L, 5)
X = [1]+[0]*L
for _ in range(6): X = mul(X, E5l, L)
for _ in range(7): X = mul(X, Pl, L)
bad = 0; rows = []
for K in range(L+1):
    N = 5*K+4
    tot = 0; pieces = [0]*5; fib_nz = 0; fib = 0
    for n in range(1, N+1):
        for k in range(1, N//n+1):
            t = n*k
            if t % 5 == 0: continue
            c = (k**3+5*k)//6
            # pezzo r = |κ'| mod 5: separa H per residuo di κ'
            h = H[N-t]; tot += c*h; fib += 1; fib_nz += (h % 5 != 0)
    rows.append((K, tot, X[K], fib, fib_nz))
    if (tot - 2*X[K]) % 5: bad += 1
print(f"|R1'| ≡ 2·x0 mod 5 per K <= {L}: discordanze {bad}")
for r in rows[:6] + rows[8:9] + rows[13:14]:
    print(f"K={r[0]}: |R1'| = {r[1]}, x0 = {r[2]}, fibre (n,k) {r[3]} di cui con conteggio ≢ 0 mod 5: {r[4]}")
