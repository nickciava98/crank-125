"""k60: Λ = (1 - E1^5/E5)/5 ha coefficienti Σ_{e|t} (e/5)·e (Ramanujan), ≡ σ3(t) ≡ collane di una taglia (mod 5)."""
L = 800
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(n+1-i): c[i+j] += x*b[j]
    return c
E1 = eul(L); E5 = eul(L, 5); P5 = [1]+[0]*L
inv5 = [0]*(L+1); inv5[0] = 1                       # 1/E5
for k in range(5, L+1, 5):
    for m in range(k, L+1): inv5[m] += inv5[m-k]
E15 = [1]+[0]*L
for _ in range(5): E15 = mul(E15, E1, L)
Q = mul(E15, inv5, L)
leg = lambda d: [0, 1, -1, -1, 1][d % 5]
lam = [0] + [(-Q[t]) // 5 for t in range(1, L+1)]
e1 = sum(1 for t in range(1, L+1) if -Q[t] % 5 or lam[t] != sum(leg(e)*e for e in range(1, t+1) if t % e == 0))
e2 = sum(1 for t in range(1, L+1) if (lam[t] - sum((k**3+5*k)//6 for k in range(1, t+1) if t % k == 0)) % 5)
print(f"t <= {L}: Λ_t = Σ (e/5) e: discordanze {e1}; Λ_t ≡ Σ_(k|t) (k^3+5k)/6 (collane di una taglia) mod 5: discordanze {e2}")
