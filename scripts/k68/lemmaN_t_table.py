from math import comb
import sys
for t in (5, 7, 11, 13):
    S = t * (t - 1)
    # dp[s][a][b] = #{r in {0..t-1}^i : sum r = s, sum i r = a, sum i^2 r = b}
    dp = {(0, 0, 0): 1}
    for i in range(t):
        nd = {}
        for (s, a, b), v in dp.items():
            for x in range(t):
                key = (s + x, (a + i * x) % t, (b + i * i * x) % t)
                nd[key] = nd.get(key, 0) + v
        dp = nd
    ok = True; exc = {}
    for rho in range(1, t):
        nS = (S - rho) // t + 1
        d = [[dp.get((rho + t * s, 0, v), 0) for v in range(t)] for s in range(nS)]
        base = [d[0][v] - d[0][0] for v in range(t)]          # = Δe(v)
        for s in range(nS):
            want = [base[v] * (-1) ** s * comb(t - 2, s) for v in range(t)]
            got = [d[s][v] - d[s][0] for v in range(t)]
            if want != got: ok = False
        exc[rho] = base
    print(t, "d_s(v)-d_s(0) = Δe(v)(-1)^s C(t-2,s):", ok, "Δe:", {r: exc[r] for r in list(exc)[:3]})
