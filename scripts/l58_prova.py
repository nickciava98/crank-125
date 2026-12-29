# Giro 7 (09/12/2026): prova della validita' delle celle (Teorema CC) con i modelli locali.
# Una cella e' P.f_L.M.f_R.Q (due blocchi) o P.f.Q (un blocco). Firma della cella: l'insieme S dei riempimenti
# ordinati e, per f in S, rank(w_f) - rank(w_f0) mod 5. Lemma L (modello locale): la firma e' quella della parola
# locale Pp.f_L.M'.f_R.Qp, con Pp il resto del pre (contesto e), Qp = 1^yQ 2 1^y1Q (o vuoto), M' come sotto.
# Classi: D (M con >= 2 due: firma prodotto, si controllano i due lati), C1 (M = 1^y 2 1^t), C0 (M = 1^c), U (un blocco).
import sys
from itertools import product
from collections import Counter, defaultdict
from multiprocessing import Pool

W4 = ['1111', '112', '121', '211', '22']
PP = {'L0': '', 'e-inf': '2', 'e0': '22', 'e1': '212', 'e3': '21112'}
# contesti di Q realizzabili (l59_Qrigidi, dimostrato): vuota, 2111^m (yQ, y1Q) = (0, 3), 221.2111^(m-1) = (0, 0)
QP = [('vuoto', ''), ((0, 3), '2111'), ((0, 0), '2')]


def tails(w):
    i = w.find('2')
    if i < 0:
        return len(w), []
    return i, [len(x) for x in w[i + 1:].split('2')]


def ordered(w):
    a, b = tails(w)
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def rank(w):
    a, b = tails(w)
    big = (max(b) + 2) if b else (1 if a else 0)
    return big - (a + len(b))


def firma(words):
    """words: lista (etichetta, parola). Restituisce (S, offsets) canonica."""
    S = [(f, w) for f, w in words if ordered(w)]
    if not S:
        return ()
    r0 = rank(S[0][1])
    return tuple((f, (rank(w) - r0) % 5) for f, w in S)


def molt(fi, m):
    """molteplicita' massima di un valore (a meno di traslazione) <= m ?"""
    c = Counter(v for f, v in fi)
    return max(c.values(), default=0) <= m


B = int(sys.argv[2]) if len(sys.argv) > 2 else 45


def lato_sinistro(args):
    pk, y, t1 = args
    out = []
    for f in range(5):
        out.append(((f,), PP[pk] + W4[f] + '1' * y + '2' + '1' * t1 + '2' + '1' * 999))
    return firma(out)


def lato_destro(args):
    xp, x, qk, qw = args
    out = []
    for f in range(5):
        out.append(((f,), '2' + '1' * xp + '2' + '1' * x + W4[f] + qw))
    return firma(out)


def c1(args):
    pk, y, t, qk, qw = args
    out = [((f, g), PP[pk] + W4[f] + '1' * y + '2' + '1' * t + W4[g] + qw) for f in range(5) for g in range(5)]
    return (pk, y, t, qk), firma(out)


def c0(args):
    pk, c, qk, qw = args
    out = [((f, g), PP[pk] + W4[f] + '1' * c + W4[g] + qw) for f in range(5) for g in range(5)]
    return (pk, c, qk), firma(out)


def u1(args):
    pk, qk, qw = args
    out = [((f,), PP[pk] + W4[f] + qw) for f in range(5)]
    return (pk, qk), firma(out)


if __name__ == '__main__':
    npr = int(sys.argv[1])
    print('riquadro dei parametri B =', B, flush=True)
    with Pool(npr) as P:
        # D: due lati
        Ls = defaultdict(list)
        for args, s in zip([(pk, y, t1) for pk in PP for y in range(B) for t1 in range(B)],
                           P.map(lato_sinistro, [(pk, y, t1) for pk in PP for y in range(B) for t1 in range(B)], 200)):
            Ls[s].append(args)
        Rargs = [(xp, x, qk, qw) for xp in range(B) for x in range(B) for qk, qw in QP]
        Rs = defaultdict(list)
        for args, s in zip(Rargs, P.map(lato_destro, Rargs, 500)):
            Rs[s].append(args)
        print('D: firme sinistre', len(Ls), 'destre', len(Rs), flush=True)
        badD = []
        for sl in Ls:
            for sr in Rs:
                if not sl or not sr:
                    continue
                prod_ = [((a, b), (u + v) % 5) for (a, u) in sl for (b, v) in sr]
                if not molt(prod_, 5):
                    # accoppiamento: M ordinata con almeno due 2 da' t1 <= x' (t1 = x' se M ha due 2)
                    tmin = min(a[2] for a in Ls[sl])
                    xmax = max(a[0] for a in Rs[sr])
                    badD.append((sl, sr, tmin <= xmax))
        print('D: coppie non valide', len(badD), 'di cui realizzabili con t1 <= x\'', sum(b[2] for b in badD), flush=True)
        for sl, sr, ok_ in badD[:20]:
            print('   L', sl, Ls[sl][:3], '| R', sr, Rs[sr][:3])
        # C1
        A = [(pk, y, t, qk, qw) for pk in PP for y in range(B) for t in range(B) for qk, qw in QP if (y + t + 2) % 5 == 1]
        bad1 = [(a, s) for a, s in P.imap_unordered(c1, A, 2000) if s and not molt(s, 5)]
        print('C1: modelli', len(A), 'non validi', len(bad1), flush=True)
        for a, s in bad1[:20]:
            print('   ', a, s)
        A = [(pk, c, qk, qw) for pk in PP for c in range(B) for qk, qw in QP if c % 5 == 1]
        bad0 = [(a, s) for a, s in P.imap_unordered(c0, A, 200) if s and not molt(s, 5)]
        print('C0: modelli', len(A), 'non validi', len(bad0), flush=True)
        for a, s in bad0[:20]:
            print('   ', a, s)
        A = [(pk, qk, qw) for pk in PP for qk, qw in QP]
        badU = [(a, s) for a, s in P.imap_unordered(u1, A) if s and not molt(s, 1)]
        print('U: modelli', len(A), 'non validi', len(badU), flush=True)
        for a, s in badU:
            print('   ', a, s)
