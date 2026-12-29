# Punto 4, Lemma M: maj(w) = somma delle prime celle dei domino di w. Allora sum_{W_n} q^maj = D_n(q) =
# sum_j q^{j^2} [n - j, j]_q (polinomi di Schur), D_n = D_{n-1} + q^{n-1} D_{n-2}, e per n = 5k + 4 le classi di
# c (maj + e n2) mod 5 sono uguali per c = 1..4, e = 0, 1 (q-Lucas). Controlli:
# 1. ricorrenza = enumerazione per n <= 20; 2. D_{5k+4}(zeta) = 0 per k <= 400 (aritmetica esatta mod q^5 - 1);
# 3. classi uguali per enumerazione, n = 4..24; 4. le altre e (2, 3, 4) non funzionano (n = 9).
import sys
from collections import Counter
sys.path.insert(0, '../ramo-B')
from fam import comps  # noqa: E402


def maj(w):
    p = m = 0
    for ch in w:
        if ch == '2':
            m += p + 1
        p += int(ch)
    return m


def mulq(v, s):  # v * q^s mod q^5 - 1
    return [v[(i - s) % 5] for i in range(5)]


# 1. ricorrenza vs enumerazione (polinomi interi)
D = {0: Counter({0: 1}), 1: Counter({0: 1})}
for n in range(2, 21):
    D[n] = Counter(D[n - 1])
    for e, c in D[n - 2].items():
        D[n][e + n - 1] += c
for n in range(0, 21):
    assert D[n] == Counter(maj(w) for w in comps(n)), n
print('1. sum_W q^maj = D_n(q) con D_n = D_{n-1} + q^{n-1} D_{n-2}: verificato n <= 20')
# 2. D_n mod q^5 - 1, per c e e
for c in (1, 2, 3, 4):
    for e in (0, 1):
        a, b = [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]  # D_0, D_1 come vettori dei residui di c(maj + e n2)
        bad = []
        for n in range(2, 2006):
            nb = [x + y for x, y in zip(b, mulq(a, c * (n - 1 + e)))]
            a, b = b, nb
            if n % 5 == 4 and len(set(b)) != 1:
                bad.append(n)
        assert not bad, (c, e, bad[:3])
print('2. classi di c(maj + e n2) mod 5 uguali su W_n, n = 5k+4 <= 2004, c = 1..4, e = 0, 1 (ricorrenza esatta)')
for n in range(4, 25, 5):
    for e in (0, 1):
        cnt = Counter((maj(w) + e * w.count('2')) % 5 for w in comps(n))
        assert len(set(cnt[i] for i in range(5))) == 1
print('3. enumerazione diretta n = 4, 9, ..., 24: classi uguali')
for e in (2, 3, 4):
    cnt = Counter((maj(w) + e * w.count('2')) % 5 for w in comps(9))
    print('4. e =', e, 'n = 9: classi', [cnt[i] for i in range(5)])
