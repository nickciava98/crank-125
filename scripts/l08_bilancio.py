# Punto 5: i numeri del bilancio delle lunghezze. t | F(l+1) solo per z(t) | l+1; nuclei di ogni livello esistono.
import itertools
from collections import Counter


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def core_counts(t, NMAX, R):
    cnt = Counter()
    for c in itertools.product(range(-R, R + 1), repeat=t - 1):
        c = list(c) + [-sum(c)]
        s = t * sum(x * x for x in c) // 2 + sum(i * x for i, x in enumerate(c))
        if s <= NMAX:
            cnt[s] += 1
    return cnt


for t, r in ((5, 4), (7, 5), (11, 6)):
    ls = [l for l in range(1, 200) if fib(l + 1) % t == 0]
    z = ls[0] + 1
    print('t =', t, 'z(t) =', z, '| l con t | F(l+1): tutti l+1 multipli di z:', all((l + 1) % z == 0 for l in ls),
          '| finestra minima z-1 =', z - 1, 'contro r_t =', r, ': d_t =', z - 1 - r)
for t, r, R, NMAX in ((7, 5, 3, 110), (11, 6, 2, 140)):
    cnt = core_counts(t, NMAX, R)
    lv = [cnt[t * i + r] for i in range((NMAX - r) // t + 1)]
    print('t =', t, 'a_t(t i + r) per i = 0..', len(lv) - 1, ':', lv[:10], '... tutti > 0:', all(lv))
