"""k60: il residuo R1 di A0 dopo l'azione libera sulle collane con >= 2 taglie di parte.
A0 ≅ {(κ', [T], π)}: |κ'| + |T| + 5|π| = N, 5 ∤ |T|, T a minimo nullo. Le collane con T su >= 2 taglie sono libere
(rotazione del vettore della taglia minima). R1 = quelle con T su una sola taglia n, k parti (nk = |T|):
#collane = (k^3+5k)/6 = C(k+1,3) + k. Qui: |R1| per pezzo r = |κ'| mod 5, confronto con 3·x0 mod 5 (P0) e con x0."""
L = 30   # K <= L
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
P5s = [0]*(NL+1)                     # π con parti moltiplicate per 5
for j in range(NL//5+1): P5s[5*j] = P[j]
S1 = [0]*(NL+1)                      # collane di una sola taglia, peso t = n·k, 5 ∤ t
for n in range(1, NL+1):
    for k in range(1, NL//n+1):
        if (n*k) % 5: S1[n*k] += (k**3 + 5*k)//6
G = mul(S1, P5s, NL)                 # (collana, π)
x0 = mul(pw := [1]+[0]*L, [0], 0) if False else None
E1l = eul(L); E5l = eul(L, 5); Pl = pinv(L)
X = [1]+[0]*L
for _ in range(6): X = mul(X, E5l, L)
for _ in range(7): X = mul(X, Pl, L)
out = []
for K in range(L+1):
    N = 5*K+4
    pieces = [sum(C[a]*G[N-a] for a in range(r, N+1, 5)) for r in range(4)]
    out.append((K, [p % 5 for p in pieces], (3*X[K]) % 5, sum(pieces), X[K]))
bad = [o for o in out if any(p != o[2] for p in o[1])]
print("pezzi di R1 ≡ 3·x0 mod 5 per K <=", L, ": discordanze", len(bad))
for o in out[:6] + [out[8]]:
    print(f"K={o[0]}: |R1| = {o[3]}, x0 = {o[4]}, rapporto {o[3]/max(o[4],1):.1f}")
