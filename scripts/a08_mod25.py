# Giro approfondimento (09/12/2026), punto 4: Teorema CA_25.
# (1) sigma_25(lambda) = 5*kappa(c) + e2, con c il 5-nucleo, Q il 5-quoziente,
#     e2 = sum i|Q_i| mod 5 se |Q| non = 0 mod 5, altrimenti e2 = kappa(mu1), mu1 = nucleo (5s+4) dato dal Lemma 1.
#     Controllo: 25 classi uguali su P_n per n = 24, 49, 74 (n = 25k+24).
# (2) Stime elementari delle ordinate per cella (blocchi di 24 celle, 75025 riempimenti, m = 3001 per blocco):
#     a un blocco <= p(24); a due blocchi <= N_L * p(24), con N_L = parole di somma 24 con le code non decrescenti
#     tranne l'ultima (contate esattamente) e il bound 1 + sum_{j<=22} p(j).
# (3) Celle di CC con z = 25 dalle partizioni a n = 49, 74: massimo di ordinate per cella contro m.
# Uso: a08_mod25.py [nmax_sigma] [processi]
import sys
from collections import Counter, defaultdict
from multiprocessing import Pool

from clib import abacus, kappa_vec, lemN_inv_vec, parts


def sigma25(lam):
    c, Q = abacus(lam)
    k1 = kappa_vec(c)
    q = sum(sum(x) for x in Q)
    if q % 5:
        e2 = sum(i * sum(Q[i]) for i in range(5)) % 5
    else:
        e2 = kappa_vec(lemN_inv_vec(c))
    return 5 * k1 + e2


def sig_chunk(lams):
    return Counter(sigma25(l) for l in lams)


def words(s):
    if s == 0:
        return ['']
    out = ['1' + w for w in words(s - 1)]
    if s >= 2:
        out += ['2' + w for w in words(s - 2)]
    return out


def tails(w):
    i = w.find('2')
    return [] if i < 0 else [len(x) for x in w[i + 1:].split('2')]


def nondecr(b):
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def pcount(N):
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for n in range(k, N + 1):
            p[n] += p[n - k]
    return p


def word(lam):
    a = lam.count(1)
    return '1' * a + ''.join('2' + '1' * (x - 2) for x in sorted(x for x in lam if x >= 2))


def cell_chunk(args):
    n, lams = args
    z = 25
    K = (n - 24) // 25
    out = []
    for lam in lams:
        w = word(lam)
        cuts = {0}
        s = 0
        for ch in w:
            s += int(ch)
            cuts.add(s)
        F = [j for j in range(K + 1) if z * j in cuts and z * j + 24 in cuts]
        G = sorted({F[0], F[-1]})
        key = []
        out_w = ''
        s, i = 0, 0
        while i < len(w):
            if s in [z * j for j in G]:
                e = s + 24
                while s < e:
                    s += int(w[i])
                    i += 1
                out_w += '#'
            else:
                out_w += w[i]
                s += int(w[i])
                i += 1
        out.append(out_w)
    return Counter(out)


if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 49
    npr = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    p = pcount(30)
    W24 = words(24)
    assert len(W24) == 75025 and 75025 % 25 == 0
    nord = sum(1 for w in W24 if nondecr(tails(w)))
    nL = sum(1 for w in W24 if nondecr(tails(w)[:-1]))
    boundL = 1 + sum(p[j] for j in range(23))
    m1, m2 = 75025 // 25, 75025 ** 2 // 25
    print(f'(2) ordinate di somma 24 = {nord} (p(24) = {p[24]}) <= m1 = {m1}: {nord <= m1}')
    print(f'    N_L = {nL} <= 1 + sum_(j<=22) p(j) = {boundL}; N_L * p(24) = {nL * p[24]} <= m2 = {m2}: '
          f'{nL * p[24] <= m2}')
    with Pool(npr) as P:
        for n in range(24, nmax + 1, 25):
            L = list(parts(n))
            cnt = Counter()
            for c in P.map(sig_chunk, [L[i::npr * 4] for i in range(npr * 4)]):
                cnt += c
            vals = [cnt[i] for i in range(25)]
            print(f'(1) n={n} p={len(L)} classi sigma25: min {min(vals)} max {max(vals)} uguali {len(set(vals)) == 1}',
                  flush=True)
            if n >= 49:
                cc = Counter()
                for c in P.map(cell_chunk, [(n, L[i::npr * 4]) for i in range(npr * 4)]):
                    cc += c
                worst = max(cc.items(), key=lambda x: x[1] / (m1 if x[0].count('#') == 1 else m2))
                over = sum(1 for k, v in cc.items() if v > (m1 if k.count('#') == 1 else m2))
                print(f'(3) n={n} celle con ordinate {len(cc)}, oltre m {over}, peggiore {worst[1]} ordinate in '
                      f'una cella a {worst[0].count("#")} blocchi', flush=True)
