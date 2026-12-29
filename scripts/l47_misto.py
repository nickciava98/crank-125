# Punto 2, Lemma J2''': con t-1 coordinate libere (n_{t-1} = -somma) la differenza seconda mista di t*i con passo M
# vale t*M^2 per ogni coppia k != l, mentre per una somma di blocchi separati vale 0. Controllo esatto (Fraction).
import random
from fractions import Fraction

for t, r, p in [(7, 5, 8), (11, 6, 10)]:
    M = 2 * t * p

    def ti(n):
        m = list(n) + [-sum(n)]
        return Fraction(t * sum(x * x for x in m) + 2 * sum(k * x for k, x in enumerate(m)) - 2 * r, 2)

    random.seed(1)
    vals = set()
    for _ in range(2000):
        n = [random.randint(-20, 20) for _ in range(t - 1)]
        k, l = random.sample(range(t - 1), 2)

        def sh(a, b):
            m = list(n)
            m[k] += a * M
            m[l] += b * M
            return ti(m)

        vals.add(sh(1, 1) - sh(1, 0) - sh(0, 1) + sh(0, 0))
    print('t =', t, 'differenze miste di t*i:', sorted(vals), 'atteso t*M^2 =', t * M * M)
