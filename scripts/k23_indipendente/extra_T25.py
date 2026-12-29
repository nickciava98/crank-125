import sys
from collections import Counter
from verifica import core_quotient, a_gf, inv_euler_power


def parts_iter(n):
    # iterative generator of partitions in descending order
    a = [n]
    while True:
        yield a
        i = len(a) - 1
        while i >= 0 and a[i] == 1:
            i -= 1
        if i < 0:
            return
        rem = len(a) - i
        x = a[i] - 1
        del a[i:]
        a.append(x)
        rem += 0
        total = rem
        while total > x:
            a.append(x)
            total -= x
        if total:
            a.append(total)


def check(T, n):
    fib = Counter()
    for lam in parts_iter(n):
        core, quot = core_quotient(tuple(lam), T)
        wt = sum(sum(q) for q in quot)
        assert n - sum(core) == T * wt
        fib[wt] += 1
    A = a_gf(T, n)
    R = inv_euler_power(T, n // T + 1)
    pred = {m: A[n - T * m] * R[m] for m in range(n // T + 1)}
    diff = [m for m in pred if pred[m] != fib.get(m, 0)]
    return fib, pred, diff


import os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "extra_uscita.txt")


def emit(line):
    with open(OUT, "a") as fh:
        fh.write(line + "\n")


def report(T, n, fib):
    A = a_gf(T, n)
    R = inv_euler_power(T, n // T + 1)
    pred = [A[n - T * m] * R[m] for m in range(n // T + 1)]
    diff = [m for m in range(n // T + 1) if pred[m] != fib.get(m, 0)]
    return diff, pred


bad = []
for n in range(41):
    fib, pred, diff = check(25, n)
    if diff:
        bad.append((n, diff))
emit(f"Extra T=25, n<=40, enumerazione diretta vs formula: disaccordi = {bad}")

n = 74
fib5, fib25 = Counter(), Counter()
for lam in parts_iter(n):
    lam = tuple(lam)
    for T, fib in ((5, fib5), (25, fib25)):
        core, quot = core_quotient(lam, T)
        wt = sum(sum(q) for q in quot)
        assert n - sum(core) == T * wt
        fib[wt] += 1
for T, fib in ((5, fib5), (25, fib25)):
    diff, pred = report(T, n, fib)
    emit(f"Extra T={T} n=74 enumerazione diretta: totale={sum(fib.values())}; disaccordi con formula = {diff}; "
         f"mod 125 = {[fib.get(m, 0) % 125 for m in range(n // T + 1)]}")
