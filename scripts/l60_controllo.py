# Giro 7: secondo controllo del Lemma L (modello locale). Per ogni cella reale con ordinate (n dato) si leggono
# P, M, Q, il contesto del pre e quello di Q, e si confronta la firma reale con quella del modello locale di l58
# (per la classe D: il prodotto dei due lati). Stampa il numero di celle per classe e le discordanze.
import sys
from collections import Counter
from itertools import product
sys.path.insert(0, '.')
from l50_blocchi import free_blocks, refill
from l58_prova import firma, lato_sinistro, lato_destro, c1, c0, u1, W4
from clib import parts, iota


def cut_at(w, pos):
    p = 0
    for i, ch in enumerate(w):
        if p == pos:
            return w[:i], w[i:]
        p += int(ch)
    return w, ''


def pctx(P):
    if P == '':
        return 'L0'
    a = P.find('2')
    b = [len(x) for x in P[a + 1:].split('2')]
    assert b[-1] == 0
    if len(b) == 1:
        return 'e-inf'
    return {0: 'e0', 1: 'e1', 3: 'e3'}[b[-2]]


def qctx(Q):
    if Q == '':
        return 'vuoto', ''
    a = Q.find('2')
    b = [len(x) for x in Q[a + 1:].split('2')]
    return (a, b[0]), '1' * a + '2' + '1' * b[0]


def tails(M):
    a = M.find('2')
    if a < 0:
        return len(M), []
    return a, [len(x) for x in M[a + 1:].split('2')]


n = int(sys.argv[1])
seen = set()
cnt = Counter()
bad = 0
for lam in parts(n):
    w = iota(lam)
    F = free_blocks(w, n)
    G = tuple(sorted({F[0], F[-1]}))
    base = refill(w, n, {j: 0 for j in G})
    if (base, G) in seen:
        continue
    seen.add((base, G))
    fills = list(product(range(5), repeat=len(G)))
    real = firma([(f, refill(w, n, dict(zip(G, f)))) for f in fills])
    L, R = G[0], G[-1]
    P, rest = cut_at(base, 5 * L)
    pk = pctx(P)
    if len(G) == 1:
        qk, qw = qctx(rest[4:])
        loc = u1((pk, qk, qw))[1]
        cl = 'U'
    else:
        M, Q = cut_at(rest[4:], 5 * R - 5 * L - 4)
        Q = Q[4:]
        qk, qw = qctx(Q)
        y, b = tails(M)
        if len(b) == 0:
            loc = c0((pk, y, qk, qw))[1]; cl = 'C0'
        elif len(b) == 1:
            loc = c1((pk, y, b[0], qk, qw))[1]; cl = 'C1'
        else:
            sl = lato_sinistro((pk, y, b[0]))
            sr = lato_destro((b[-2], b[-1], qk, qw))
            loc = tuple(sorted((((a,) + (bb,)), (u + v) % 5) for ((a,), u) in sl for ((bb,), v) in sr)) if sl and sr else ()
            cl = 'D'
            real = tuple(sorted(((f[0], f[1]), v) for f, v in real))
            if loc and real:
                r0 = dict(loc)[real[0][0]] if real[0][0] in dict(loc) else None
                loc = tuple((f, (v - r0) % 5) for f, v in loc) if r0 is not None else loc
    if cl != 'D':
        real = tuple(real)
    cnt[cl] += 1
    if tuple(real) != tuple(loc):
        bad += 1
        if bad <= 5:
            print('DISCORDANZA', cl, base, G, real, loc)
print('n', n, 'celle per classe', dict(cnt), 'discordanze', bad)
