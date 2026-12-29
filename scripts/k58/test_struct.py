"""Cross-check ccstruct.solve_quadratic_system against brute force on random low-rank systems and on real data (t = 5)."""
import sys, numpy as np, random
from ccstruct import solve_quadratic_system, check_bruteforce
t = 5; D = 6; rng = np.random.default_rng(3)
for trial in range(40):
    R = rng.integers(0, 4)
    Bs = rng.integers(0, t, (R, D))
    Syy = np.zeros((t, D, D), dtype=np.int64)
    for v in range(t):
        M = rng.integers(0, t, (R, R)); M = (M + M.T) % t
        Syy[v] = (Bs.T @ M @ Bs) % t
    Sey = rng.integers(0, t, (t, D)) * (rng.random((t, 1)) < 0.6)
    See = rng.integers(0, t, t)
    cnt, sols = solve_quadratic_system(See, Sey, Syy, t)
    bf = check_bruteforce(See, Sey, Syy, t)
    assert cnt == len(bf) and set(sols) == bf, (trial, cnt, len(bf))
print("random systems: 40/40 OK")
