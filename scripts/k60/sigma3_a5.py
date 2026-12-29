"""k60: σ3(t) ≡ (t/5)·a5(t-1) (mod 5) per 5 ∤ t, e a5(t-1) = Σ_{d|t} (d/5)·t/d (GKS 1990), controllati in interi."""
L = 3000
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
import numpy as np
P = pinv(L); E5 = eul(L, 5)
a = P[:]
for _ in range(5):
    b = [0]*(L+1)
    for i, x in enumerate(E5):
        if x:
            for j in range(L+1-i): b[i+j] += x*a[j]
    a = b
leg = lambda d: [0, 1, -1, -1, 1][d % 5]
e1 = sum(1 for t in range(1, L+1) if a[t-1] != sum(leg(d)*(t//d) for d in range(1, t+1) if t % d == 0))
e2 = sum(1 for t in range(1, L+1) if t % 5 and (sum(d**3 for d in range(1, t+1) if t % d == 0) - leg(t)*a[t-1]) % 5)
print(f"t <= {L}: a5(t-1) = Σ (d/5) t/d: discordanze {e1}; σ3(t) ≡ (t/5) a5(t-1) mod 5: discordanze {e2}")
