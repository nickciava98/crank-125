"""k64: Lemma per F₂ ≡ 0 (mod 25) e R₁′ ≡ 0 (mod 5): [q^N] C(q)·S(q)·C(q^5) ≡ 0 (mod 5) per N ≡ 14, 19, 24 (mod 25),
S(q) = Σ_{5∤t} σ*(t) q^t, σ*(t) = Σ_{k|t} (k³+5k)/6; e [q^m] C(q)^2 ≡ 0 (mod 5) per m ≡ 2, 3, 4 (mod 5) (per B_lev)."""
import sys
NM = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(min(n+1-i, len(b))): c[i+j] = (c[i+j] + x*b[j]) % 25
    return c
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] = (e[m] - e[m-k]) % 25
    return e
def pinv(n):
    p = [0]*(n+1); p[0] = 1
    for k in range(1, n+1):
        for m in range(k, n+1): p[m] = (p[m] + p[m-k]) % 25
    return p
P = pinv(NM); E5 = eul(NM, 5)
C = P[:]
for _ in range(5): C = mul(C, E5, NM)
S = [0]*(NM+1)
for t in range(1, NM+1):
    if t % 5: S[t] = sum((k**3+5*k)//6 for k in range(1, t+1) if t % k == 0) % 25
C5 = [0]*(NM+1)
for i in range(0, NM//5+1): C5[5*i] = C[i]
X = mul(mul(C, S, NM), C5, NM)
bad = [N for N in range(NM+1) if N % 25 in (14, 19, 24) and X[N] % 5]
print(f"[q^N] C·S·C(q^5) ≢ 0 mod 5 con N ≡ 14, 19, 24 (mod 25), N ≤ {NM}: {len(bad)} {bad[:10]}")
other = [r for r in range(25) if any(X[N] % 5 for N in range(r, NM+1, 25))]
print("classi N mod 25 dove compare un coefficiente ≢ 0 mod 5:", other)
C2 = mul(C, C, NM)
bad2 = [m for m in range(NM+1) if m % 5 in (2, 3, 4) and C2[m] % 5]
print(f"[q^m] C^2 ≢ 0 mod 5 con m ≡ 2, 3, 4, m ≤ {NM}: {len(bad2)}")
