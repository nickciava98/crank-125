import sys
from collections import Counter


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def core_quotient(lam, t):
    length = len(lam)
    k = ((length + t - 1) // t) * t
    if k == 0:
        k = t
    parts = list(lam) + [0] * (k - length)
    beta = [parts[i] + (k - 1 - i) for i in range(k)]
    runners = [[] for _ in range(t)]
    for b in beta:
        runners[b % t].append(b // t)
    quotient = []
    for r in runners:
        r.sort(reverse=True)
        s = len(r)
        q = [r[i] - (s - 1 - i) for i in range(s)]
        quotient.append(tuple(x for x in q if x > 0))
    core_beta = []
    for j, r in enumerate(runners):
        core_beta.extend(j + t * p for p in range(len(r)))
    core_beta.sort(reverse=True)
    core = [core_beta[i] - (k - 1 - i) for i in range(k)]
    core = tuple(x for x in core if x > 0)
    return core, quotient


def series_mul(a, b, N):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, N + 1 - i):
            if b[j]:
                c[i + j] += x * b[j]
    return c


def inv_euler_power(t, N):
    # coefficients of 1/(q;q)^t: apply 1/(1-q^k) t times by prefix sums
    c = [0] * (N + 1)
    c[0] = 1
    for _ in range(t):
        for k in range(1, N + 1):
            for i in range(k, N + 1):
                c[i] += c[i - k]
    return c


def partition_numbers(N):
    return inv_euler_power(1, N)


def euler_product_scaled(t, N):
    # (q^t;q^t)_inf truncated
    c = [0] * (N + 1)
    c[0] = 1
    for k in range(1, N // t + 1):
        step = k * t
        for i in range(N, step - 1, -1):
            c[i] -= c[i - step]
    return c


def a_gf(t, N):
    e = euler_product_scaled(t, N)
    res = [1] + [0] * N
    base = e
    p = t
    while p:
        if p & 1:
            res = series_mul(res, base, N)
        p >>= 1
        if p:
            base = series_mul(base, base, N)
    return series_mul(res, partition_numbers(N), N)


def a_abacus(t, N, B):
    # enumerate bead-count vectors s_j = K + n_j, sum n_j = 0, compute core size from beads
    counts = [0] * (N + 1)
    K = B + 1
    k = t * K

    def rec(j, acc):
        if j == t - 1:
            last = -sum(acc)
            if abs(last) > B:
                return
            vec = acc + [last]
            sb = 0
            for jj, nj in enumerate(vec):
                s = K + nj
                sb += jj * s + t * s * (s - 1) // 2
            size = sb - k * (k - 1) // 2
            if 0 <= size <= N:
                counts[size] += 1
            return
        for x in range(-B, B + 1):
            rec(j + 1, acc + [x])

    rec(0, [])
    return counts


def main():
    out = []
    w = out.append
    ok_all = True

    # --- Punto 1
    w("== Punto 1: enumerazione diretta vs a_t(n-tm) r_t(m) ==")
    for t, nmax in ((5, 30), (7, 25)):
        A = a_gf(t, nmax)
        R = inv_euler_power(t, nmax)
        bad = 0
        core_counts = Counter()
        for n in range(nmax + 1):
            fib = Counter()
            for lam in partitions(n):
                core, quot = core_quotient(lam, t)
                wt = sum(sum(q) for q in quot)
                if n - sum(core) != t * wt:
                    w(f"  ERRORE peso t={t} lam={lam}")
                    bad += 1
                fib[wt] += 1
                if wt == 0:
                    core_counts[n] += 1
            for m in range(n // t + 1):
                pred = A[n - t * m] * R[m]
                if fib.get(m, 0) != pred:
                    bad += 1
                    w(f"  DISACCORDO t={t} n={n} m={m}: enum={fib.get(m,0)} formula={pred}")
        core_ok = all(core_counts[n] == A[n] for n in range(nmax + 1))
        w(f"t={t}, n<={nmax}: disaccordi fibre={bad}; a_t da enumerazione = a_t da GF: {core_ok}")
        ok_all &= bad == 0 and core_ok

    for t, N, B in ((5, 120, 9), (7, 40, 4)):
        A = a_gf(t, N)
        Ab = a_abacus(t, N, B)
        same = A == Ab
        w(f"Controllo GF vs abaco (vettori di perline) t={t}, k<={N}: {same}")
        ok_all &= same

    # --- Punto 2
    w("")
    w("== Punto 2: numero di m con |F_m(n)| != 0 mod M e mod t^2 ==")
    cases = [
        (5, 25, [24, 49, 74, 99]),
        (5, 125, [74, 99, 124, 224, 249, 349, 374]),
        (5, 625, [599, 1224]),
        (5, 3125, [2474]),
        (7, 49, [47, 96, 145]),
        (7, 343, [2301]),
        (11, 121, [116, 237]),
        (11, 1331, [721]),
    ]
    tables = {}
    for t in (5, 7, 11):
        N = max(n for tt, _, ns in cases if tt == t for n in ns)
        tables[t] = (a_gf(t, N), inv_euler_power(t, N // t + 1))
    P = partition_numbers(2474)
    for t, M, ns in cases:
        A, R = tables[t]
        for n in ns:
            fib = [A[n - t * m] * R[m] for m in range(n // t + 1)]
            nM = sum(1 for f in fib if f % M)
            nt2 = sum(1 for f in fib if f % (t * t))
            s_ok = sum(fib) == P[n]
            w(f"t={t} M={M} n={n}: m=0..{n//t} ({len(fib)} fibre); #m non0 mod M = {nM}; "
              f"#m non0 mod t^2={t*t} = {nt2}; somma=p(n): {s_ok}; p(n) mod M = {P[n] % M}")
            ok_all &= s_ok

    # --- Punto 3
    w("")
    w("== Punto 3: |F_m(n)| mod 125, t=5 ==")
    A, R = tables[5]
    for n in (99, 124):
        vals = [(A[n - 5 * m] * R[m]) % 125 for m in range(n // 5 + 1)]
        w(f"n={n}: " + " ".join(f"m{m}:{v}" for m, v in enumerate(vals)))

    # --- Punto 4
    w("")
    w("== Punto 4: T=25, fibre del 25-peso mod 125 ==")
    T = 25
    N = 374
    A25 = a_gf(T, N)
    R25 = inv_euler_power(T, N // T + 1)
    for n in (74, 99, 124, 224, 249, 374):
        fib = [A25[n - T * m] * R25[m] for m in range(n // T + 1)]
        s_ok = sum(fib) == P[n]
        ok_all &= s_ok
        w(f"n={n}: " + " ".join(f"m{m}:{f % 125}" for m, f in enumerate(fib))
          + f"  | #non0 mod 125 = {sum(1 for f in fib if f % 125)}; somma=p(n): {s_ok}; p(n) mod 125 = {P[n] % 125}")

    w("")
    w(f"ESITO GLOBALE controlli interni: {'OK' if ok_all else 'DISACCORDI PRESENTI'}")
    text = "\n".join(out) + "\n"
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
