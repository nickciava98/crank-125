# Giro approfondimento (09/12/2026), punto 1: certificato del Teorema CA_t (celle agnostiche), t = 7, 11.
# Afferma: in ogni cella ci sono al piu' |C|/t parole ordinate. Celle: G = {L, R}; se L = R si rifanno anche il segmento
# g_L del prefisso (se L >= 1) e i segmenti h_1..h_q del suffisso che esistono (q = 2). Solo valori di verita' delle
# condizioni d'ordine (nessun residuo): Lemma T' con passo 1, riquadro d(A+1). Contesti a soprainsieme.
# Ogni conteggio si fa due volte: forme affini valutate e parola concreta. Uso: a04_certificato_agnostico.py t [proc]
import sys
from collections import defaultdict
from itertools import product
from multiprocessing import Pool

Z = {5: 5, 7: 8, 11: 10}
T = int(sys.argv[1]) if len(sys.argv) > 1 else 7
ZZ = Z[T]
QDEPTH = 2


def comps(s):
    if s == 0:
        return ['']
    out = ['1' + w for w in comps(s - 1)]
    if s >= 2:
        out += ['2' + w for w in comps(s - 2)]
    return out


FILL = comps(ZZ - 1)
SEG = comps(ZZ - 2)
NF, NS = len(FILL), len(SEG)
M1 = NF // T
M2 = NF * NF // T
PP = {'L0': '', 'e-inf': '2'}
for e in range(ZZ - 1):
    PP['e%d' % e] = '2' + '1' * e + '2'
QP = {'vuota': ''}
for q in range(ZZ - 1):
    QP['q%d' % q] = '2' + '1' * q


def const(d, a):
    return tuple([0] * d + [a])


def par(d, i):
    v = [0] * (d + 1)
    v[i] = 1
    return tuple(v)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def toks(word, d):
    return [('1', const(d, 1)) if ch == '1' else ('2',) for ch in word]


def analizza(tk, d):
    a = const(d, 0)
    tails = []
    for x in tk:
        if x[0] == '2':
            tails.append(const(d, 0))
        elif tails:
            tails[-1] = add(tails[-1], x[1])
        else:
            a = add(a, x[1])
    return a, tails


def confronti(tails):
    return [sub(tails[i + 1], tails[i]) for i in range(len(tails) - 1)]


def ev(f, p):
    return sum(c * v for c, v in zip(f, p)) + f[-1]


def tipo_ok(f):
    c = f[:-1]
    pos = [x for x in c if x > 0]
    neg = [x for x in c if x < 0]
    return all(abs(x) <= 1 for x in c) and len(pos) <= 1 and len(neg) <= 1


def code_str(w):
    i = w.find('2')
    if i < 0:
        return len(w), []
    return i, [len(x) for x in w[i + 1:].split('2')]


def ord_str(w):
    _, b = code_str(w)
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def modello(pre, pieces, d):
    tk = toks(pre, d)
    for x in pieces:
        tk += toks(x, d) if isinstance(x, str) else [('1', par(d, x[1]))]
    return tk


def stringa(pre, pieces, p):
    return pre + ''.join(x if isinstance(x, str) else '1' * p[x[1]] for x in pieces)


def prepara():
    out = {}
    for name, d, pieces_of in (
            ('C1', 2, lambda f, g, qk: [FILL[f], ('1', 0), '2', ('1', 1), FILL[g], QP[qk]]),
            ('C0', 1, lambda f, g, qk: [FILL[f], ('1', 0), FILL[g], QP[qk]])):
        ctx = {}
        for pk, qk in product(PP, QP):
            items = []
            for f, g in product(range(NF), repeat=2):
                pieces = pieces_of(f, g, qk)
                _, tl = analizza(modello(PP[pk], pieces, d), d)
                items.append(((f, g), confronti(tl), PP[pk], pieces))
            ctx[(pk, qk)] = items
        out[name] = (d, ctx)
    d = 2
    ctx = {}
    for pk in PP:
        items = []
        for f in range(NF):
            pieces = [FILL[f], ('1', 0), '2', ('1', 1), '2']
            _, tl = analizza(modello(PP[pk], pieces, d), d)
            items.append(((f,), confronti(tl[:-1]), PP[pk], pieces))
        ctx[pk] = items
    out['DL'] = (d, ctx)
    ctx = {}
    for qk in QP:
        items = []
        for g in range(NF):
            pieces = [('1', 0), '2', ('1', 1), FILL[g], QP[qk]]
            _, tl = analizza(modello('2', pieces, d), d)
            items.append(((g,), confronti(tl), '2', pieces))
        ctx[qk] = items
    out['DR'] = (d, ctx)
    return out


MODELLI = prepara()


def forme(cl):
    d, ctx = cl
    return {c for items in ctx.values() for it in items for c in it[1] if any(c[:-1])}


def conta(args):
    name, key, plist = args
    d, ctx = MODELLI[name]
    items = ctx[key]
    out = []
    for p in plist:
        s1 = tuple(f for f, cm, _, _ in items if all(ev(c, p) >= 0 for c in cm))
        s2 = []
        for f, _, pre, pieces in items:
            w = stringa(pre, pieces, p)
            if name == 'DL':
                w += '1' * 10 ** 4
            if ord_str(w):
                s2.append(f)
        out.append((name, key, p, s1, tuple(s2)))
    return out


def contesti_U():
    """(etichetta, prefisso fisso, numero di segmenti a sinistra, numero a destra, suffisso fisso)"""
    lefts = [('L=0', None, 0), ('L=1', '', 1)] + [('L>=2 ' + k, v, 1) for k, v in PP.items() if k != 'L0']
    rights = [('R=K', 0, '')] + [('R=K-%d' % j, j, '') for j in range(1, QDEPTH + 1)]
    rights += [('R<K-%d %s' % (QDEPTH, k), QDEPTH, v) for k, v in QP.items() if k != 'vuota']
    return [(lk + ' | ' + rk, pre, nl, nr, suf) for (lk, pre, nl) in lefts for (rk, nr, suf) in rights]


def conta_U(c):
    lab, pre, nl, nr, suf = c
    n = 0
    tot = 0
    for g in (SEG if nl else ['']):
        for f in FILL:
            for hs in product(SEG, repeat=nr):
                w = (pre or '') + (g + '2' if nl else '') + f + ''.join('2' + h for h in hs) + suf
                tot += 1
                if ord_str(w):
                    n += 1
    size = NF * NS ** (nl + nr)
    assert tot == size
    return lab, n, size // T


if __name__ == '__main__':
    npr = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    print('t =', T, 'z =', ZZ, 'riempimenti', NF, 'segmenti', NS, 'm (2 blocchi) =', M2)
    A = {}
    for name in MODELLI:
        F = forme(MODELLI[name])
        assert all(tipo_ok(f) for f in F)
        A[name] = max((abs(f[-1]) for f in F), default=0)
        print('classe', name, 'd =', MODELLI[name][0], 'forme', len(F), 'A =', A[name])
    AD = max(A['DL'], A['DR'])
    NB = {'C1': 2 * (A['C1'] + 1), 'C0': A['C0'] + 1, 'D': 4 * (AD + 1)}
    print("riquadri d(A+1):", NB, flush=True)
    jobs = []
    for key in MODELLI['C1'][1]:
        for y in range(NB['C1'] + 1):
            jobs.append(('C1', key, [(y, u) for u in range(NB['C1'] + 1)]))
    for key in MODELLI['C0'][1]:
        jobs.append(('C0', key, [(c,) for c in range(NB['C0'] + 1)]))
    for nm in ('DL', 'DR'):
        for key in MODELLI[nm][1]:
            for y in range(NB['D'] + 1):
                jobs.append((nm, key, [(y, u) for u in range(NB['D'] + 1)]))
    with Pool(npr) as P:
        res = [r for rr in P.imap_unordered(conta, jobs, 4) for r in rr]
        resU = P.map(conta_U, contesti_U())
    disc = [r for r in res if r[3] != r[4]]
    print('modelli a due blocchi valutati', len(res), 'discordanze forme/stringhe', len(disc))
    # eccezioni ammesse: solo punti non compressi (c < A+2, quindi c' = c reale) che non esistono per K >= K0:
    # c = 0 viola |M| = c = 1 (mod z); c = 1 nel contesto (L0, vuota) vuol dire |M| = z(K-0) - (z-1) = 1, cioe' K = 1.
    excC = []
    for name in ('C1', 'C0'):
        cattivi = [r for r in res if r[0] == name and len(r[3]) > M2]
        for r in cattivi:
            c = r[2][0]
            if name == 'C0' and c == 0:
                excC.append((r[1], r[2], len(r[3]), 'c = 0: |M| non = 1 mod z'))
            elif name == 'C0' and c == 1 and r[1] == ('L0', 'vuota'):
                excC.append((r[1], r[2], len(r[3]), 'K = 1'))
            else:
                excC.append((r[1], r[2], len(r[3]), 'NON AMMESSA'))
        mx = max(len(r[3]) for r in res if r[0] == name and all(e[:2] != (r[1], r[2]) for e in excC))
        print(name, 'massimo ordinate fuori dalle eccezioni', mx, '<= m =', M2, mx <= M2)
    for e in excC:
        print('    eccezione', e)
    L, R = defaultdict(set), defaultdict(set)
    for name, key, p, s1, _ in res:
        if name == 'DL':
            L[s1].add(p[1])
        elif name == 'DR':
            R[s1].add(p[0])
    over, real = 0, 0
    worstD = 0
    for sl, sr in product(L, R):
        k = len(sl) * len(sr)
        if k > M2:
            over += 1
            if min(L[sl]) <= max(R[sr]):
                real += 1
                print('    D realizzabile oltre m', len(sl), len(sr), min(L[sl]), max(R[sr]))
        elif min(L[sl]) <= max(R[sr]):
            worstD = max(worstD, k)
    print('D: firme sinistre', len(L), 'destre', len(R), 'coppie oltre m', over, 'realizzabili oltre m', real,
          'massimo realizzabile', worstD, '<= m =', M2)
    worstU = max(resU, key=lambda r: r[1] / r[2])
    KU = {'L=0 | R=K': 0, 'L=0 | R=K-1': 1, 'L=1 | R=K': 1, 'L=0 | R=K-2': 2, 'L=1 | R=K-1': 2}
    badU = [r for r in resU if r[1] > r[2]]
    print('U: contesti', len(resU), 'oltre m', len(badU))
    K0 = 0
    for r in badU:
        k = KU.get(r[0])
        print('    U oltre m', r, 'esiste solo per K =', k)
        if k is None:
            K0 = 10 ** 9
        else:
            K0 = max(K0, k + 1)
    for e in excC:
        if e[3] == 'K = 1':
            K0 = max(K0, 2)
        elif e[3] == 'NON AMMESSA':
            K0 = 10 ** 9
    worstU = max((r for r in resU if r[1] <= r[2]), key=lambda r: r[1] / r[2])
    print('U: peggiore fra quelli entro m', worstU)
    ok = not disc and real == 0 and K0 < 10 ** 9
    print('ESITO', ('ogni cella ha al piu |C|/t ordinate per ogni K >= %d' % K0) if ok else 'NON DIMOSTRATO')
