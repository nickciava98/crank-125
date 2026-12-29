# Giro certezza (09/12/2026), punto 1: certificato della parte (i) del Teorema CC.
# Modelli locali con parametri (y, t, c, t1, x', x) come forme affini. Il motore simbolico calcola le code come forme,
# raccoglie tutte le disuguaglianze di ordine, controlla che siano del tipo p_i - p_j + a o +-p_i + a, ricava
# A = max |a| e il riquadro [0, d(A+5)]^d del lemma di compressione; poi valuta le firme sul riquadro, due volte
# (forme valutate e parola concreta). Uso: c01_certificato.py [processi]
import sys
from collections import defaultdict, Counter
from itertools import product
from multiprocessing import Pool

W4 = ['1111', '112', '121', '211', '22']
PP = {'L0': '', 'e-inf': '2', 'e0': '22', 'e1': '212', 'e3': '21112'}
QP = {'vuota': '', '2111^m': '2111', '221.2111^m': '2'}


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
    """code come forme: (a, [t_1..t_r]); le corse di 1 si sommano"""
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


# --- parole concrete (secondo metodo, sulle stringhe) ---
def code_str(w):
    i = w.find('2')
    if i < 0:
        return len(w), []
    return i, [len(x) for x in w[i + 1:].split('2')]


def ord_str(w):
    _, b = code_str(w)
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def rank_str(w):
    a, b = code_str(w)
    return (b[-1] + 2 - a - len(b)) if b else 1 - a


# --- modelli ---
# ogni modello: lista di (chiave di riempimento, token simbolici, stringa-funzione), un insieme di code "di bordo"
# escluse dai confronti per i lati di D, e la funzione valore.
def modello_parola(pre, pieces, d):
    """pieces: lista di stringhe o ('1', i) (corsa di 1 del parametro i). Restituisce token e funzione stringa."""
    tk = toks(pre, d)
    for x in pieces:
        if isinstance(x, str):
            tk += toks(x, d)
        else:
            tk.append(('1', par(d, x[1])))
    return tk


def stringa(pre, pieces, p):
    s = pre
    for x in pieces:
        s += x if isinstance(x, str) else '1' * p[x[1]]
    return s


def firma_simb(items, p):
    """items: lista (chiave, cmp_forms, val_form). Firma canonica a meno di traslazione."""
    S = [(f, ev(v, p) % 5) for f, cm, v in items if all(ev(c, p) >= 0 for c in cm)]
    if not S:
        return ()
    v0 = S[0][1]
    return tuple((f, (v - v0) % 5) for f, v in S)


CLASSI = {}


def prepara():
    """costruisce le forme simboliche di ogni modello; restituisce dict classe -> (d, contesti)"""
    out = {}
    # C1: P f_L 1^y 2 1^t f_R Q, parametri (y, t)
    d = 2
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f, g in product(range(5), repeat=2):
            pieces = [W4[f], ('1', 0), '2', ('1', 1), W4[g], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            val = sub(add(tl[-1], const(d, 2)), add(a, const(d, len(tl))))
            items.append(((f, g), confronti(tl), val))
            strs.append(((f, g), PP[pk], pieces))
        ctx[(pk, qk)] = (items, strs)
    out['C1'] = (d, ctx)
    # C0: P f_L 1^c f_R Q, parametro c
    d = 1
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f, g in product(range(5), repeat=2):
            pieces = [W4[f], ('1', 0), W4[g], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            val = sub(add(tl[-1], const(d, 2)), add(a, const(d, len(tl)))) if tl else sub(const(d, 1), a)
            items.append(((f, g), confronti(tl), val))
            strs.append(((f, g), PP[pk], pieces))
        ctx[(pk, qk)] = (items, strs)
    out['C0'] = (d, ctx)
    # D, lato sinistro: P f_L 1^y 2 1^t1 2 ; confronti fino a t1 compresa, valore -a - r. Parametri (y, t1)
    d = 2
    ctx = {}
    for pk in PP:
        items, strs = [], []
        for f in range(5):
            pieces = [W4[f], ('1', 0), '2', ('1', 1), '2']
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            tl = tl[:-1]  # l'ultima coda (aperta) appartiene all'interno di M
            val = sub(const(d, 0), add(a, const(d, len(tl))))
            items.append(((f,), confronti(tl), val))
            strs.append(((f,), PP[pk], pieces))
        ctx[pk] = (items, strs)
    out['DL'] = (d, ctx)
    # D, lato destro: 2 1^x' 2 1^x f_R Q ; valore ultima coda - r. Parametri (x', x)
    ctx = {}
    for qk in QP:
        items, strs = [], []
        for g in range(5):
            pieces = [('1', 0), '2', ('1', 1), W4[g], QP[qk]]
            tk = modello_parola('2', pieces, d)
            a, tl = analizza(tk, d)
            val = sub(tl[-1], const(d, len(tl)))
            items.append(((g,), confronti(tl), val))
            strs.append(((g,), '2', pieces))
        ctx[qk] = (items, strs)
    out['DR'] = (d, ctx)
    # U: P f Q, senza parametri
    d = 0
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f in range(5):
            pieces = [W4[f], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            val = sub(add(tl[-1], const(d, 2)), add(a, const(d, len(tl)))) if tl else sub(const(d, 1), a)
            items.append(((f,), confronti(tl), val))
            strs.append(((f,), PP[pk], pieces))
        ctx[(pk, qk)] = (items, strs)
    out['U'] = (d, ctx)
    return out


def forme(cl):
    d, ctx = cl
    F = set()
    for items, _ in ctx.values():
        for _, cm, _ in items:
            for c in cm:
                if any(c[:-1]):
                    F.add(c)
    return F


def controllo_doppio(args):
    """firma da forme valutate = firma da stringhe concrete (valori a meno di traslazione)"""
    name, key, p = args
    d, ctx = MODELLI[name]
    items, strs = ctx[key]
    fs = firma_simb(items, p)
    S = []
    for (f, pre, pieces) in strs:
        w = stringa(pre, pieces, p)
        if name == 'DL':
            w += '1' * (10 ** 4)  # la coda dopo t1 e' interna a M: qui non vincola
        if not ord_str(w):
            continue
        a, b = code_str(w)
        if name == 'DL':
            v = -a - len(b)
        elif name == 'DR':
            v = b[-1] - len(b)
        else:
            v = rank_str(w)
        S.append((f, v % 5))
    fc = () if not S else tuple((f, (v - S[0][1]) % 5) for f, v in S)
    return name, key, p, fs, fc


MODELLI = prepara()


def massimo_molt(fi):
    c = Counter(v for _, v in fi)
    return max(c.values(), default=0)


if __name__ == '__main__':
    npr = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    A = {}
    for name in ['C1', 'C0', 'DL', 'DR', 'U']:
        F = forme(MODELLI[name])
        assert all(tipo_ok(f) for f in F), (name, [f for f in F if not tipo_ok(f)])
        A[name] = max((abs(f[-1]) for f in F), default=0)
        print('classe', name, 'd =', MODELLI[name][0], 'forme non costanti', len(F), 'A =', A[name])
        for f in sorted(F):
            print('   ', f)
    AD = max(A['DL'], A['DR'], 0)
    NB = {'C1': 2 * (A['C1'] + 5), 'C0': 1 * (A['C0'] + 5), 'D': 4 * (AD + 5)}
    print('riquadri d(A+5):', NB, flush=True)
    jobs = []
    for key in MODELLI['C1'][1]:
        for y in range(NB['C1'] + 1):
            for t in range(NB['C1'] + 1):
                if (y + t) % 5 == 4:
                    jobs.append(('C1', key, (y, t)))
    for key in MODELLI['C0'][1]:
        for c in range(NB['C0'] + 1):
            if c % 5 == 1:
                jobs.append(('C0', key, (c,)))
    for key in MODELLI['DL'][1]:
        for y in range(NB['D'] + 1):
            for t1 in range(NB['D'] + 1):
                jobs.append(('DL', key, (y, t1)))
    for key in MODELLI['DR'][1]:
        for xp in range(NB['D'] + 1):
            for x in range(NB['D'] + 1):
                jobs.append(('DR', key, (xp, x)))
    for key in MODELLI['U'][1]:
        jobs.append(('U', key, ()))
    with Pool(npr) as P:
        res = P.map(controllo_doppio, jobs, 2000)
    disc = [r for r in res if r[3] != r[4]]
    print('modelli valutati', len(res), 'discordanze forme/stringhe', len(disc), flush=True)
    bad = defaultdict(list)
    L, R = defaultdict(set), defaultdict(set)
    for name, key, p, fs, _ in res:
        if name == 'C1' or name == 'C0':
            if massimo_molt(fs) > 5:
                bad[name].append((key, p, fs))
        elif name == 'U':
            if massimo_molt(fs) > 1:
                bad[name].append((key, p, fs))
        elif name == 'DL':
            L[fs].add(p[1])
        else:
            R[fs].add(p[0])
    for name in ['C1', 'C0']:
        print(name, 'modelli', sum(1 for r in res if r[0] == name), 'non validi', len(bad[name]))
    print('U modelli', sum(1 for r in res if r[0] == 'U'), 'non validi', len(bad['U']))
    for b in bad['U']:
        print('    U non valido', b[0], b[2])
    badD, realD = 0, 0
    for sl, sr in product(L, R):
        if len(sl) < 2 or len(sr) < 2:
            continue
        prod_ = [((a, b), (u + v) % 5) for (a, u) in sl for (b, v) in sr]
        if massimo_molt(prod_) > 5:
            badD += 1
            if min(L[sl]) <= max(R[sr]):
                realD += 1
                print('    D realizzabile non valida', sl, sr)
    print('D firme sinistre', len(L), 'destre', len(R), 'coppie non valide', badD, 'realizzabili (t1 <= x\')', realD)
