"""Theorem W on the 25-cores (row 11): a 25-core gamma <-> (kappa; kappa_0..kappa_4) (5-core and 5-quotient, whose
components are 5-cores), |gamma| = |kappa| + 5 S, S = sum |kappa_r|.  Fibre of S on the 25-cores of N:
a_5(N - 5S) * c_5(S), c_5 = coefficients of C(q)^5, C = sum a_5(m) q^m.  Prints the fibres mod 125 for N = 124, 249.
Check: sum over S = a_25(N)."""
exec(open("weight_fibers.py").read().split("N = 2500")[0])
a5, p, _ = ser(5, 400); a25, _, _ = ser(25, 400)
c5 = [1] + [0] * 400
for _ in range(5):
    c5 = [sum(c5[i] * a5[m - i] for i in range(m + 1)) for m in range(401)]
for N in (124, 249, 374):
    fib = [(S, a5[N - 5 * S] * c5[S]) for S in range(N // 5 + 1)]
    assert sum(v for _, v in fib) == a25[N]
    bad = [(S, v % 125) for S, v in fib if v % 125]
    print(f"N = {N}: a25 = {a25[N]} ({a25[N] % 125} mod 125); fibres of S not divisible by 125: {len(bad)} of {len(fib)}: {bad[:8]}")
    # pieces S mod 5
    print("   by S mod 5:", [sum(v for S, v in fib if S % 5 == c) % 125 for c in range(5)])
