# Ramo T §4 (12/12/2026): O(N) = p(N), H(N) = 1 + sum_{j<=N-2} p(j); condizioni del Lemma O per T = t^a,
# z = z(T); Lemma G (passo 24, costante 8016); controllo che H(N) contato sulle parole coincida con la formula.
# Uso: t01_bounds.py [NMAX]
import sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1400
p = [0] * (NMAX + 1); p[0] = 1
for k in range(1, NMAX + 1):
    for n in range(k, NMAX + 1):
        p[n] += p[n - k]
H = [1 + sum(p[j] for j in range(0, N - 1)) for N in range(NMAX + 1)]
F = [0, 1]
while len(F) < NMAX + 30:
    F.append(F[-1] + F[-2])


def words(N):
    if N == 0:
        return [()]
    if N == 1:
        return [(1,)]
    return [(1,) + w for w in words(N - 1)] + [(2,) + w for w in words(N - 2)]


def runs(w):
    r = [0]
    for x in w:
        if x == 2:
            r.append(0)
        else:
            r[-1] += 1
    return r


def nd(l):
    return all(a <= b for a, b in zip(l, l[1:]))


for N in range(0, 21):
    W = words(N)
    o = sum(1 for w in W if nd(runs(w)[1:]))
    h = sum(1 for w in W if nd(runs(w)[1:-1]))
    assert (o, h, len(W)) == (p[N], H[N], F[N + 1]), N
print('parole = formula per N <= 20: O = p, H = 1 + somma p, |W| = F(N+1)')
print('H(23), H(24), H(7), H(13), O(24) =', H[23], H[24], H[7], H[13], p[24], ' c =', H[23] + H[24])
assert H[23] + H[24] == 8016 and F[25] == 75025
# passo 24 e Fibonacci
for N in range(0, NMAX - 24):
    assert H[N + 24] <= 8016 * H[N] and F[N + 25] >= 75025 * F[N + 1]
for q in range(2, 60):
    assert 264 * (q + 1) * 8016 ** q <= 10 * 75025 ** q
print('passo 24, Fibonacci e disuguaglianza q>=2: ok')
# Lemma G su tutto il range: N >= 48, T = floor(11(N+1)/10)
for N in range(48, NMAX):
    T = 11 * (N + 1) // 10
    assert T * H[N] <= F[N + 1], N
print('Lemma G: T*H(N) <= F(N+1) per 48 <= N <', NMAX, 'con T = floor(11(N+1)/10)')


def zt(t, a):
    return {5: 5, 7: 8, 11: 10}[t] * t ** (a - 1)


for t in (5, 7, 11):
    for a in range(1, 6):
        z = zt(t, a); T = t ** a
        if z - 1 > NMAX:
            continue
        c1 = T * p[z - 1] <= F[z]; c2 = T * H[z - 1] * p[z - 1] <= F[z] ** 2
        print(f't={t} a={a} z={z} T={T} T|F(z)={F[z] % T == 0} un blocco {c1} due blocchi {c2} '
              f'T*O/F = {T * p[z - 1] / F[z]:.3g} T*H*O/F^2 = {T * H[z - 1] * p[z - 1] / F[z] ** 2:.3g}')
