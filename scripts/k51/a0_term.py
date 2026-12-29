"""k51: insieme terminale di A_0 dopo le rotazioni dei quozienti dei componenti: 6-uple di 5-nuclei (k', rho_0..rho_4)
con |k'| + sum |rho_i| = S, sum i|rho_i| = 0 mod 5, |k'| != 4 mod 5. Conteggio mod 5 per S = 4 mod 5 (il totale N).
Se e' sempre 0 mod 5 il terminale si puo' dividere da solo; altrimenti servono anche le code."""
L = 300
def pinv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
def mul(a, b): return [sum(a[i] * b[m - i] for i in range(m + 1)) for m in range(len(a))]
P = pinv(L); E = [0] * (L + 1); E[0] = 1
for k in range(5, L + 1, 5):
    for m in range(L, k - 1, -1): E[m] -= E[m - k]
C = P[:]
for _ in range(5): C = mul(C, E)
# 5-uple di nuclei con mu' = sum i|rho_i| mod 5: G[r][m]
G = [[0] * (L + 1) for _ in range(5)]; G[0][0] = 1
for i in range(5):
    H = [[0] * (L + 1) for _ in range(5)]
    for r in range(5):
        for m in range(L + 1):
            if G[r][m]:
                for k in range(L + 1 - m):
                    if C[k]: H[(r + i * k) % 5][m + k] += G[r][m] * C[k]
    G = H
out = []
for S in range(4, L + 1, 5):
    tot = sum(C[a] * G[0][S - a] for a in range(S + 1) if a % 5 != 4)
    out.append((S, tot % 5))
print("S, terminale mod 5:", out[:40])
print("sempre 0:", all(v == 0 for _, v in out))
