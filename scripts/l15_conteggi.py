# Punto 2: conteggi per una forma a lunghezze esatte. o_t(i) = a_t(t i + r_t)/t orbite di beta, a_t(t i) nuclei
# di taglia t i (bersaglio di una J: orbite -> nuclei di t i), F(t i + 1) parole di lunghezza t i.
import sys
NM = 800


def euler(n, step=1):
    e = [0] * (n + 1)
    k = 0
    while True:
        hit = False
        for kk in ([0] if k == 0 else [k, -k]):
            g = kk * (3 * kk - 1) // 2 * step
            if g <= n:
                e[g] += (-1) ** (kk % 2)
                hit = True
        if not hit:
            break
        k += 1
    return e


def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(n + 1 - i):
                c[i + j] += x * b[j]
    return c


def inv(a, n):
    b = [0] * (n + 1)
    b[0] = 1
    for m in range(1, n + 1):
        b[m] = -sum(a[i] * b[m - i] for i in range(1, m + 1))
    return b


P = inv(euler(NM), NM)


def acore(t):
    Et = euler(NM, t)
    s = [1] + [0] * NM
    for _ in range(t):
        s = mul(s, Et, NM)
    return mul(s, P, NM)


for t, r in ((7, 5), (11, 6), (5, 4)):
    a = acore(t)
    imax = (NM - r) // t
    o = [a[t * i + r] // t for i in range(imax + 1)]
    assert all(a[t * i + r] % t == 0 for i in range(imax + 1))
    c = [a[t * i] for i in range(imax + 1)]
    print('t =', t, 'o_t(i) =', o[:12])
    print('       a_t(t i) =', c[:12])
    bad = [i for i in range(imax + 1) if o[i] > c[i]]
    print('       i <=', imax, 'con o_t(i) > a_t(t i):', bad[:20])
    ratio = [round(c[i] / o[i], 3) for i in (1, 2, 5, 10, 20, imax)]
    print('       rapporto a_t(t i)/o_t(i) per i = 1,2,5,10,20,%d:' % imax, ratio)
