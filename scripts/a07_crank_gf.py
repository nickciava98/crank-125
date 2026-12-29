# Giro approfondimento (09/12/2026): controllo numerico dell'equidistribuzione del crank di Andrews-Garvan mod t
# (t = 5, 7, 11) su n = t k + r_t, due modi: (1) funzione generatrice prod (1-q^j)/((1-zq^j)(1-q^j/z)) ridotta mod
# z^t - 1, con la correzione n = 1; (2) conteggio diretto sulle partizioni per n <= 60.
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400


def gf(t, N):
    # coefficienti in Z[z]/(z^t - 1) di sum_n M(m mod t, n) q^n (definizione GF, vale come crank per n > 1)
    A = [[0] * t for _ in range(N + 1)]
    A[0][0] = 1
    for j in range(1, N + 1):
        # moltiplica per 1/(1 - z q^j) e 1/(1 - z^-1 q^j), poi per (1 - q^j)
        for s in (1, -1):
            for n in range(j, N + 1):
                for r in range(t):
                    A[n][(r + s) % t] += A[n - j][r]
        for n in range(N, j - 1, -1):
            for r in range(t):
                A[n][r] -= A[n - j][r]
    return A


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def crank(l):
    w = l.count(1)
    return l[0] if w == 0 else sum(1 for x in l if x > w) - w


for t, r in ((5, 4), (7, 5), (11, 6)):
    A = gf(t, N)
    bad = [n for n in range(r, N + 1, t) if n > 1 and len(set(A[n])) != 1]
    dirbad = []
    for n in range(r, 61, t):
        c = [0] * t
        for l in parts(n):
            c[crank(l) % t] += 1
        if c != A[n] or len(set(c)) != 1:
            dirbad.append(n)
    print(f't={t}: n = {t}k+{r} <= {N} con classi diverse (GF): {bad}; discordanze/non uguali dirette n<=60: {dirbad}')
