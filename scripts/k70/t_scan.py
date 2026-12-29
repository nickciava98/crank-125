"""k70 (giro 64, riga 6): la via di C125 al livello t³, scelta dello scarto d (n = t·N + d, d ≡ n mod t).
Criterio strutturale (adversarial review RN-001, giro 64; è quello di k67 per t = 7): d è «coerente» se esiste r ≢ 0 con
|A₀(t)(N)| ≡ r·p(n)/t² (mod t) su TUTTA la progressione n = t²K + c₂ (24n ≡ 1 mod t²), K ≤ KMAX; allora |A₀| ≡ 0 a ogni
bersaglio con t³ | p(n). Si stampa anche il vecchio criterio («≡ 0 ai primi due bersagli con t³ | p(n)»), che per t = 11
lascia passare d = 39 per coincidenza (cade a n = 2899).
|A₀(t)(N)| = Σ_s a_t(s)·[q^w]P^t/t (t ∤ w, s + w = N), come k67/t7_counts.py.
I bersagli sono i primi n con 24n ≡ 1 (mod t²) e t³ | p(n) (per t = 7 sono sporadici: 929, 1615; la progressione di
Watson dove 343 | p(n) sempre è n ≡ 2301 mod 2401). Uso: python3 t_scan.py"""
def pv(n):
    p = [0] * (n + 1); p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1): p[m] += p[m - k]
    return p
def A0series(t, N):
    P = pv(N)
    def mul(a, b):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j in range(N + 1 - i): c[i + j] += x * b[j]
        return c
    Et = [0] * (N + 1); Et[0] = 1
    for k in range(t, N + 1, t):
        for _ in range(t):
            for m in range(N, k - 1, -1): Et[m] -= Et[m - k]
    At = mul(Et, P)
    Pt = P[:]
    for _ in range(t - 1): Pt = mul(Pt, P)
    Qt = [Pt[w] // t if w % t else 0 for w in range(N + 1)]
    return mul(At, Qt)
for t, nmax in ((5, 1300), (7, 2400), (11, 3500)):
    c2 = next(c for c in range(t * t) if (24 * c) % (t * t) == 1)
    P = pv(nmax); A = A0series(t, nmax // t)
    prog = list(range(c2, nmax + 1, t * t))
    T = [n for n in prog if P[n] % t ** 3 == 0]
    print(f"t={t}: progressione n = {t*t}K + {c2}, n ≤ {nmax} ({len(prog)} termini); bersagli con t³ | p(n): {T}")
    old = [d for d in range(c2 % t, T[0] + 1, t) if all(A[(n - d) // t] % t == 0 for n in T[:2])]
    print(f"  criterio vecchio (≡ 0 ai primi due bersagli): d = {old}")
    for d in old:
        print(f"    d={d}: |A0| mod {t} ai bersagli {T} = {[A[(n - d) // t] % t if n >= d else None for n in T]}")
    good = []
    for d in range(c2 % t, c2 + 1, t):
        ns = [n for n in prog if n >= d]
        rs = set()
        for n in ns:
            pn = (P[n] // (t * t)) % t; a = A[(n - d) // t] % t
            if pn == 0: rs.add('z' if a == 0 else 'x')
            else: rs.add(a * pow(pn, -1, t) % t)
        if 'x' not in rs and len(rs - {'z'}) == 1 and 0 not in rs: good.append((d, (rs - {'z'}).pop()))
    print(f"  criterio strutturale (|A0| ≡ r·p(n)/t² su tutta la progressione): (d, r) = {good}")
