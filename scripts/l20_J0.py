# Punto 2, Lemma J0: per un t-nucleo di vettore n (somma nulla), taglia(n) + c_t = (t/2)|n + u|^2 con
# c_t = (t^2 - 1)/24 e u = (b - (t-1)/2)/t. Una mappa affine theta con taglia(theta x) = lam*taglia(x) + s (lam > 0)
# ha s = (lam - 1) c_t. Controlli: identita' su vettori casuali (e contro la taglia dell'abaco), Lemma 1 per t = 5
# (lam = 5, s = 4), e r_t = (t - 1) c_t solo per t = 5 fra i primi 5 <= t < 200.
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '../ramo-C')
from c1_gks import unabacus  # noqa: E402

random.seed(1)
for t in (5, 7, 11, 13):
    c = Fr(t * t - 1, 24)
    u = [Fr(2 * k - (t - 1), 2 * t) for k in range(t)]
    for _ in range(300):
        n = [random.randint(-4, 4) for _ in range(t - 1)]
        n.append(-sum(n))
        size = Fr(t, 2) * sum(x * x for x in n) + sum(k * x for k, x in enumerate(n))
        assert size + c == Fr(t, 2) * sum((x + y) ** 2 for x, y in zip(n, u))
    for _ in range(40):
        n = [random.randint(-2, 2) for _ in range(t - 1)]
        n.append(-sum(n))
        size = Fr(t, 2) * sum(x * x for x in n) + sum(k * x for k, x in enumerate(n))
        assert size == sum(unabacus(n, [()] * t, t))
    print('t =', t, 'c_t =', c, ': identita\' verificata (300 vettori; 40 contro l\'abaco)')


# Lemma 1 (t = 5): theta(m) con taglia 5|m| + 4  ->  s = (lam - 1) c_5 = 4
def theta(m):
    m1, m2, m3, m4 = m[1], m[2], m[3], m[4]
    return [m1 + 2 * m2 + 2 * m4 + 1, -m1 - m2 + m3 + m4 + 1, 2 * m1 + m2 + 2 * m3, -2 * m2 - 2 * m3 - m4 - 1,
            -2 * m1 - m3 - 2 * m4 - 1]


def sz5(n):
    return Fr(5, 2) * sum(x * x for x in n) + sum(k * x for k, x in enumerate(n))


for _ in range(300):
    m = [random.randint(-4, 4) for _ in range(4)]
    m = [-sum(m)] + m
    assert sz5(theta(m)) == 5 * sz5(m) + 4
print('Lemma 1: taglia(theta m) = 5 taglia(m) + 4 su 300 vettori; (lam - 1) c_5 = 4: coerente')


def isprime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


sol = [p for p in range(5, 200) if isprime(p) and (p - 1) * ((p * p - 1) // 24) == p - (p * p - 1) // 24]
print('primi 5 <= t < 200 con r_t = t - c_t uguale a (t - 1) c_t:', sol)
# r_t = t - c_t mod t (residuo di Ramanujan): verifica per 5, 7, 11
print('r_t = -c_t mod t:', {t: (-(t * t - 1) // 24) % t for t in (5, 7, 11)})
