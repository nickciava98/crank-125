# Giro certezza (09/12/2026), punto 1: secondo controllo dei lemmi di struttura e del Lemma L con i modelli di c01.
# (a) Lemmi P e Q su TUTTE le parole di W_n (n <= 29): P = (g 2)^L e Q = (2 h)^m con g, h in {111, 12, 21}.
# (b) Per ogni cella con ordinate (n <= 44, dalle partizioni): P ordinato con contesto e in {L0, -inf, 0, 1, 3},
#     Q in {vuota, (2111)^m, 221(2111)^(m-1)}, e firma reale = firma del modello di c01 (D: prodotto dei due lati).
# Uso: c02_controllo_modelli.py
import sys
import re
from itertools import product
from multiprocessing import Pool
sys.path.insert(0, '.')
from c01_certificato import MODELLI, firma_simb, code_str, ord_str, rank_str, W4

RE_P = re.compile(r'^((111|12|21)2)*$')
RE_Q = re.compile(r'^(2(111|12|21))*$')
RE_Qord = re.compile(r'^((2111)*|221(2111)*)$')


def comps(n):
    if n == 0:
        yield ''
        return
    for c in comps(n - 1):
        yield '1' + c
    if n >= 2:
        for c in comps(n - 2):
            yield '2' + c


def cuts(w):
    E, p = {0}, 0
    for ch in w:
        p += int(ch)
        E.add(p)
    return E


def free_blocks(w, n):
    E = cuts(w)
    return [j for j in range((n - 4) // 5 + 1) if 5 * j in E and 5 * j + 4 in E]


def cut_at(w, pos):
    p = 0
    for i, ch in enumerate(w):
        if p == pos:
            return w[:i], w[i:]
        p += int(ch)
    return w, ''


def split(w, n):
    F = free_blocks(w, n)
    L, R = F[0], F[-1]
    P, rest = cut_at(w, 5 * L)
    fL, rest = cut_at(rest, 4)
    if L == R:
        return F, P, fL, None, None, rest
    M, rest = cut_at(rest, 5 * (R - L) - 4)
    fR, Q = cut_at(rest, 4)
    return F, P, fL, M, fR, Q


def strutture(n):
    bad = 0
    for w in comps(n):
        F, P, fL, M, fR, Q = split(w, n)
        if not RE_P.match(P) or not RE_Q.match(Q):
            bad += 1
    return n, bad


def pctx(P):
    if P == '':
        return 'L0'
    a, b = code_str(P)
    if b[-1] != 0 or not all(b[i] <= b[i + 1] for i in range(len(b) - 2)):
        return None
    if len(b) == 1:
        return 'e-inf'
    return {0: 'e0', 1: 'e1', 3: 'e3'}.get(b[-2])


def qctx(Q):
    if Q == '':
        return 'vuota'
    if not RE_Qord.match(Q):
        return None
    return '2111^m' if Q.startswith('2111') else '221.2111^m'


def parts(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, mx), 0, -1):
        for r in parts(n - p, p):
            yield (p,) + r


def phi(lam):
    lam = sorted(lam)
    return '1' * lam.count(1) + ''.join('2' + '1' * (p - 2) for p in lam if p >= 2)


def refill(w, n, G, f):
    out = w
    for j, fi in zip(G, f):
        a, rest = cut_at(out, 5 * j)
        _, rest = cut_at(rest, 4)
        out = a + W4[fi] + rest
    return out


def firma_reale(w, n, G):
    S = []
    for f in product(range(5), repeat=len(G)):
        x = refill(w, n, G, f)
        if ord_str(x):
            S.append((f, rank_str(x) % 5))
    return () if not S else tuple((f, (v - S[0][1]) % 5) for f, v in S)


def celle(n):
    seen, cnt, bad, ctxbad = set(), {}, 0, 0
    for lam in parts(n):
        w = phi(lam)
        F, P, fL, M, fR, Q = split(w, n)
        G = tuple(sorted({F[0], F[-1]}))
        base = refill(w, n, G, (0,) * len(G))
        if base in seen:
            continue
        seen.add(base)
        real = firma_reale(w, n, G)
        pk, qk = pctx(P), qctx(Q)
        if pk is None or qk is None:
            ctxbad += 1
            continue
        if len(G) == 1:
            cl, loc = 'U', firma_simb(MODELLI['U'][1][(pk, qk)][0], ())
        else:
            y, b = code_str(M)
            if not b:
                cl, loc = 'C0', firma_simb(MODELLI['C0'][1][(pk, qk)][0], (y,))
            elif len(b) == 1:
                cl, loc = 'C1', firma_simb(MODELLI['C1'][1][(pk, qk)][0], (y, b[0]))
            else:
                cl = 'D'
                sl = firma_simb(MODELLI['DL'][1][pk][0], (y, b[0]))
                sr = firma_simb(MODELLI['DR'][1][qk][0], (b[-2], b[-1]))
                pr = [((a[0], c[0]), (u + v) % 5) for a, u in sl for c, v in sr]
                loc = () if not pr else tuple((f, (v - pr[0][1]) % 5) for f, v in pr)
        cnt[cl] = cnt.get(cl, 0) + 1
        if real != loc:
            bad += 1
    return n, cnt, bad, ctxbad


if __name__ == '__main__':
    with Pool(8) as P:
        for n, b in P.imap(strutture, [9, 14, 19, 24, 29]):
            print('(a) n', n, 'parole con P o Q fuori forma', b, flush=True)
        for n, cnt, bad, cb in P.imap(celle, [9, 14, 19, 24, 29, 34, 39, 44]):
            print('(b) n', n, 'celle con ordinate per classe', dict(sorted(cnt.items())), 'contesti fuori lista', cb,
                  'discordanze modello/reale', bad, flush=True)
