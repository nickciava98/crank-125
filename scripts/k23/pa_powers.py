"""Row 6: does the PA' obstruction extend to t^a?  For n in the progression 24n = 1 (mod t^a) (and the extra
classes where t^a | p(n)), a free action of order t^a that fixes the t-tuple ((1),...,(1)) and preserves core
sizes leaves invariant the set {(kappa, ((1)^t)) : |kappa| = n - t^2}, of size a_t(n - t^2): if t^a does not
divide it, no such action is free.  Also the same with the t-tuple of a core of size j (n - t*t*j).
Counts a_t(m) from (q^t;q^t)^t/(q;q), exact integers; cross-check by brute force for small m."""
import sys
def series_cores(t, N):
    # 1/(q;q)
    p = [0]*(N+1); p[0] = 1
    for k in range(1, N+1):
        for m in range(k, N+1): p[m] += p[m-k]
    # (q^t;q^t)^t via Euler pentagonal in q^t
    e = [0]*(N+1); e[0] = 1
    for k in range(1, N//t+1):
        for _ in range(t):
            for m in range(N, t*k-1, -1): e[m] -= e[m-t*k]
    a = [sum(e[i]*p[m-i] for i in range(m+1)) for m in range(N+1)]
    return a, p
def is_core(lam, t):
    # hook lengths
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, r in enumerate(lam):
        for j in range(r):
            if (r - j - 1) + (conj[j] - i - 1) + 1 == t: return False
    return True
def parts(n, m=None):
    if m is None: m = n
    if n == 0: yield []; return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield [k]+r
for t in (5, 7):
    a, _ = series_cores(t, 30)
    for m in range(0, 19):
        assert a[m] == sum(1 for l in parts(m) if is_core(l, t)), (t, m)
print("a_t(m) checked against brute force for t = 5, 7, m <= 18")
N = 6000
for t, amax in ((5, 5), (7, 4), (11, 3)):
    a, p = series_cores(t, N)
    for e in range(2, amax+1):
        M = t**e
        n0 = pow(24, -1, M)  # 24 n = 1 mod M
        ns = [n for n in range(N+1) if p[n] % M == 0 and n % M == n0 % M][:3]
        for n in ns:
            out = []
            for j in (1, 2, 3):
                m = n - t*t*j
                if m < 0: break
                out.append((j, a[m], a[m] % M))
            print(f"t={t} t^a={M} n={n} (24n = 1 mod t^a: {24*n % M == 1}) p(n) = 0 mod t^a: {p[n] % M == 0}; "
                  f"a_t(n - t^2 j) mod t^a for j=1,2,3: {[(j, r) for j, _, r in out]}", flush=True)
