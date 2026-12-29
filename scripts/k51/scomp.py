"""k51: scomposizione della cella di Garvan (n = 25K+24) in A_b ⊔ B tramite theta, beta (GKS) e Thm 3.3 di Garvan:
cella(a,b) ≅ A_b ⊔ B,  A_b = {(k', Q): |k'| + |Q| = (n-4)/5, 5 ∤ |Q|, mu(Q) = b},  B = {(k'', Q): |k''| + |Q|/5 = (n-24)/25, 5 | |Q|}.
Conteggi esatti dalle serie (k' e k'' 5-nuclei qualsiasi, Q 5-uple di partizioni, mu = sum i|Q_i| mod 5). Controllo:
25 * (|A_b| + |B|) = p(n) per ogni b; poi |A_b| e |B| mod 5."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, n + 1 - i):
                c[i + j] += x * b[j]
    return c
def pinv(n, step=1):
    # 1/(q^step; q^step)_inf
    p = [0] * (n + 1); p[0] = 1
    for k in range(step, n + 1, step):
        for m in range(k, n + 1):
            p[m] += p[m - k]
    return p
def euler(n, step=1):
    # (q^step; q^step)_inf
    e = [0] * (n + 1); e[0] = 1
    for k in range(step, n + 1, step):
        for m in range(n, k - 1, -1):
            e[m] -= e[m - k]
    return e
M = N
P = pinv(M)
core = mul(euler(M, 5), [0] * (M + 1), M)  # placeholder
E5 = euler(M, 5); E5_5 = [1] + [0] * M
for _ in range(5):
    E5_5 = mul(E5_5, E5, M)
core = mul(E5_5, P, M)  # a5(m)
# 5-uple con mu: G[r][m] = #{Q: |Q| = m, mu = r}
G = [[0] * (M + 1) for _ in range(5)]
G[0][0] = 1
for i in range(5):
    H = [[0] * (M + 1) for _ in range(5)]
    for r in range(5):
        for m in range(M + 1):
            if G[r][m]:
                for k in range(0, M + 1 - m):
                    if P[k]:
                        H[(r + i * k) % 5][m + k] += G[r][m] * P[k]
    G = H
p5 = [sum(G[r][m] for r in range(5)) for m in range(M + 1)]
for n in [24, 49, 74, 99, 124, 149, 174, 199, 224, 249, 274, 299, 324, 349, 374]:
    if (n - 4) // 5 > M: break
    NA = (n - 4) // 5; NB = (n - 24) // 25
    A = [sum(core[NA - w] * G[b][w] for w in range(NA + 1) if w % 5) for b in range(5)]
    B = sum(core[NB - j] * p5[5 * j] for j in range(NB + 1))
    pn = P[n] if n <= M else None
    ok = all(25 * (A[b] + B) == pn for b in range(5)) if pn is not None else "n > M"
    print(f"n={n}: |A_b| = {A}, |B| = {B}; 25(|A_b|+|B|) = p(n): {ok}; p(n) mod 125 = {pn % 125 if pn else '-'}; "
          f"|A_b| mod 5 = {[x % 5 for x in A]}, |B| mod 5 = {B % 5}")
