"""Theorem W (row 2/11): fibres of the t-weight w(lambda) = |Q| (t-quotient size) on P_n.
|{lambda |- n : w = m}| = a_t(n - t m) * r_t(m), r_t = coefficients of 1/(q;q)^t (bijection core x quotient).
Any action of a group of order t^a on P_n that preserves w leaves every fibre invariant; if it is free, t^a
divides every fibre.  Prints, for each n, the fibres not divisible by t^a (or 'all divisible')."""
import sys
def ser(t, N):
    p = [0]*(N+1); p[0] = 1
    for k in range(1, N+1):
        for m in range(k, N+1): p[m] += p[m-k]
    e = [0]*(N+1); e[0] = 1
    for k in range(1, N//t+1):
        for _ in range(t):
            for m in range(N, t*k-1, -1): e[m] -= e[m-t*k]
    a = [sum(e[i]*p[m-i] for i in range(m+1)) for m in range(N+1)]
    r = [0]*(N+1); r[0] = 1
    for _ in range(t):
        for k in range(1, N+1):
            for m in range(k, N+1): r[m] += r[m-k]
    return a, p, r
N = 2500
for t, cases in ((5, [(25, [24, 49, 74, 99]), (125, [74, 99, 124, 224, 249, 349, 374]), (625, [599, 1224])]),
                 (7, [(49, [47, 96, 145])]), (11, [(121, [116, 237])])):
    a, p, r = ser(t, N)
    for M, ns in cases:
        for n in ns:
            assert sum(a[n - t*m]*r[m] for m in range(n//t + 1)) == p[n]
            bad = [(m, a[n - t*m]*r[m] % M) for m in range(n//t + 1) if a[n - t*m]*r[m] % M]
            print(f"t={t} mod {M} n={n} p(n) mod {M} = {p[n] % M}: fibres not divisible: "
                  f"{len(bad)} of {n//t + 1}; first {bad[:6]}", flush=True)
# higher powers (row 6): 343 on 2401k + 2301, 1331 on 1331k + 721, 3125 on 2474
N = 2500
for t, M, n in ((7, 343, 2301), (11, 1331, 721), (5, 3125, 2474)):
    a, p, r = ser(t, n)
    bad = [(m, a[n - t*m]*r[m] % M) for m in range(n//t + 1) if a[n - t*m]*r[m] % M]
    sq = [(m, a[n - t*m]*r[m] % (t*t)) for m in range(n//t + 1) if a[n - t*m]*r[m] % (t*t)]
    print(f"t={t} mod {M} n={n} p(n) mod {M} = {p[n] % M}: fibres not divisible by {M}: {len(bad)} of {n//t + 1}; "
          f"first {bad[:4]}; not divisible by {t*t}: {len(sq)}", flush=True)
