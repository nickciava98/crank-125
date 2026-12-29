"""k60: le collane di 5-uple «a minimo nullo» di peso t (5 ∤ t) sono g(t)/5, g = [q^t] E5/E1^5.
Congettura: g(t)/5 ≡ σ_3(t) (mod 5) per 5 ∤ t; e per le 5-uple qualsiasi p5(t)/5 ≡ ? ."""
L = 600
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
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
P = pinv(L); E5 = eul(L, 5)
P5 = [1]+[0]*L
for _ in range(5): P5 = mul(P5, P, L)
g = mul(P5, E5, L)
s3 = lambda t: sum(d**3 for d in range(1, t+1) if t % d == 0)
bad = [t for t in range(1, L+1) if t % 5 and (g[t]//5 - s3(t)) % 5]
print(f"g(t)/5 ≡ σ3(t) mod 5 per 5∤t, t ≤ {L}: discordanze {len(bad)}", bad[:10])
bad2 = [t for t in range(1, L+1) if t % 5 and (P5[t]//5 - s3(t)) % 5]
print(f"p5(t)/5 ≡ σ3(t) mod 5: discordanze {len(bad2)} (atteso: no, p5 = g * 1/E5)")
