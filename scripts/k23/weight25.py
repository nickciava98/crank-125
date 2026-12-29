"""Theorem W for the 25-weight (size of the 25-quotient) and the 125-weight: fibres a_T(n - T j) r_T(j) mod 125."""
exec(open("weight_fibers.py").read().split("N = 2500")[0])
for T in (25, 125):
    for n in (74, 99, 124, 224, 249, 374):
        a, p, r = ser(T, n)
        fib = [(j, a[n - T*j]*r[j]) for j in range(n//T + 1)]
        assert sum(v for _, v in fib) == p[n]
        print(f"T={T} n={n}: fibres mod 125 {[(j, v % 125) for j, v in fib]}", flush=True)
