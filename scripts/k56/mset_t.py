"""k56: analogo del Teorema M per t = 7, 11. Per quali multinsiemi M di t residui mod t la statistica
b.m = sum_i b_i |lambda_i| (taglie del t-quoziente) e' uniforme mod t sulle partizioni di n, n nella progressione
t^2 k + r (49k + 47, 121k + 116)? Sum_lambda y^{b.m} = [x^n] C_t(x) prod_{b in M} P(y^b x^t), C_t = E(x^t)^t / E(x).
Interi esatti in Z[y]/(y^t - 1) (zero in Q(zeta_t) sse coefficienti uguali). Uso: mset_t.py t K (n = t^2 k + r, k < K)"""
import sys, itertools
import numpy as np
t, K = int(sys.argv[1]), int(sys.argv[2])
r = {5: 24, 7: 47, 11: 116}[t]
NS = [t * t * k + r for k in range(K)]
NMAX = max(NS)
D = NMAX // t + 1


def pvec(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for m in range(k, n + 1):
            p[m] += p[m - k]
    return p


p = pvec(NMAX)
et = [1] + [0] * NMAX
for k in range(t, NMAX + 1, t):
    for _ in range(t):
        for m in range(NMAX, k - 1, -1):
            et[m] -= et[m - k]
at = [sum(et[i] * p[m - i] for i in range(m + 1)) for m in range(NMAX + 1)]  # t-nuclei
assert all(v >= 0 for v in at)
O = object if t < 11 else np.int64


def ser(b):
    S = np.zeros((D + 1, t), O)
    S[:, :] = 0
    for m in range(D + 1):
        S[m, (b * m) % t] = p[m]
    return S


def mul(A, B):
    C = np.zeros((D + 1, t), O)
    C[:, :] = 0
    for u in range(t):
        for v in range(t):
            a, bb = A[:, u], B[:, v]
            if any(a) and any(bb):
                C[:, (u + v) % t] += np.convolve(a, bb)[:D + 1]
    return C


S = {b: ser(b) for b in range(t)}
good = []
cache = {}
def prod(ms):
    if ms in cache:
        return cache[ms]
    if len(ms) == 1:
        res = S[ms[0]]
    else:
        res = mul(prod(ms[:-1]), S[ms[-1]])
    if len(ms) <= t - 1:
        cache[ms] = res
    return res


cnt = 0
for M in itertools.combinations_with_replacement(range(t), t):
    if len(set(M)) == 1:
        continue  # costante: b.m = c*|Q|, non e' una statistica nuova (si tratta a parte)
    G = prod(M)
    cnt += 1
    ok = True
    for n in NS:
        v = [0] * t
        for w in range(n // t + 1):
            c = at[n - t * w]
            if c:
                for u in range(t):
                    v[u] += c * G[w, u]
        if len(set(v)) != 1:
            ok = False
            break
    if ok:
        good.append(M)
        print("buono:", M, flush=True)
print(f"t = {t}, n = {NS}: multinsiemi provati {cnt}, uniformi a tutti gli n: {len(good)}")
