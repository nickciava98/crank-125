# Giro approfondimento (09/12/2026), punto 1: certificato del Teorema CC_t (celle a blocchi di z-1 celle, rank mod t).
# Generalizza c01 a periodo z qualsiasi, con contesti a SOPRAINSIEME: e in {L0, -inf, 0..z-2} (ultima coda chiusa del
# prefisso), q1 in {vuota, 0..z-2} (prima coda del suffisso). Modelli P0 = '', '2', '2 1^e 2'; Q0 = '', '2 1^q1'.
# Classi C0 (M = 1^c), C1 (M = 1^y 2 1^u), D (lati separati), U (un blocco). Lemma T con modulo t sui valori:
# riquadro d(A+t) (la congruenza delle lunghezze mod z non si impone: soprainsieme). Ogni firma si calcola due volte
# (forme affini valutate e parola concreta). Uso: a02_certificato_t.py t [processi]
import sys
from collections import defaultdict, Counter
from itertools import product
from multiprocessing import Pool

Z = {5: 5, 7: 8, 11: 10}
T = int(sys.argv[1]) if len(sys.argv) > 1 else 7
ZZ = Z[T]


def comps(s):
    if s == 0:
        return ['']
    out = ['1' + w for w in comps(s - 1)]
    if s >= 2:
        out += ['2' + w for w in comps(s - 2)]
    return out


FILL = comps(ZZ - 1)
NF = len(FILL)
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


def rank_str(w):
    a, b = code_str(w)
    return (b[-1] + 2 - a - len(b)) if b else 1 - a


def modello_parola(pre, pieces, d):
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
    S = [(f, ev(v, p) % T) for f, cm, v in items if all(ev(c, p) >= 0 for c in cm)]
    if not S:
        return ()
    v0 = S[0][1]
    return tuple((f, (v - v0) % T) for f, v in S)


def rankform(a, tl, d):
    if tl:
        return sub(add(tl[-1], const(d, 2)), add(a, const(d, len(tl))))
    return sub(const(d, 1), a)


def prepara():
    out = {}
    d = 2
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f, g in product(range(NF), repeat=2):
            pieces = [FILL[f], ('1', 0), '2', ('1', 1), FILL[g], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            items.append(((f, g), confronti(tl), rankform(a, tl, d)))
            strs.append(((f, g), PP[pk], pieces))
        ctx[(pk, qk)] = (items, strs)
    out['C1'] = (d, ctx)
    d = 1
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f, g in product(range(NF), repeat=2):
            pieces = [FILL[f], ('1', 0), FILL[g], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            items.append(((f, g), confronti(tl), rankform(a, tl, d)))
            strs.append(((f, g), PP[pk], pieces))
        ctx[(pk, qk)] = (items, strs)
    out['C0'] = (d, ctx)
    d = 2
    ctx = {}
    for pk in PP:
        items, strs = [], []
        for f in range(NF):
            pieces = [FILL[f], ('1', 0), '2', ('1', 1), '2']
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            tl = tl[:-1]
            items.append(((f,), confronti(tl), sub(const(d, 0), add(a, const(d, len(tl))))))
            strs.append(((f,), PP[pk], pieces))
        ctx[pk] = (items, strs)
    out['DL'] = (d, ctx)
    ctx = {}
    for qk in QP:
        items, strs = [], []
        for g in range(NF):
            pieces = [('1', 0), '2', ('1', 1), FILL[g], QP[qk]]
            tk = modello_parola('2', pieces, d)
            a, tl = analizza(tk, d)
            items.append(((g,), confronti(tl), sub(tl[-1], const(d, len(tl)))))
            strs.append(((g,), '2', pieces))
        ctx[qk] = (items, strs)
    out['DR'] = (d, ctx)
    d = 0
    ctx = {}
    for pk, qk in product(PP, QP):
        items, strs = [], []
        for f in range(NF):
            pieces = [FILL[f], QP[qk]]
            tk = modello_parola(PP[pk], pieces, d)
            a, tl = analizza(tk, d)
            items.append(((f,), confronti(tl), rankform(a, tl, d)))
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
    name, key, plist = args
    d, ctx = MODELLI[name]
    items, strs = ctx[key]
    out = []
    for p in plist:
        fs = firma_simb(items, p)
        S = []
        for (f, pre, pieces) in strs:
            w = stringa(pre, pieces, p)
            if name == 'DL':
                w += '1' * (10 ** 4)
            if not ord_str(w):
                continue
            a, b = code_str(w)
            if name == 'DL':
                v = -a - len(b)
            elif name == 'DR':
                v = b[-1] - len(b)
            else:
                v = rank_str(w)
            S.append((f, v % T))
        fc = () if not S else tuple((f, (v - S[0][1]) % T) for f, v in S)
        out.append((name, key, p, fs, fc))
    return out


MODELLI = prepara()


def massimo_molt(fi):
    c = Counter(v for _, v in fi)
    return max(c.values(), default=0)


if __name__ == '__main__':
    npr = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    print('t =', T, 'z =', ZZ, 'riempimenti', NF, 'm1 =', NF // T, 'm2 =', NF * NF // T)
    A = {}
    for name in ['C1', 'C0', 'DL', 'DR', 'U']:
        F = forme(MODELLI[name])
        assert all(tipo_ok(f) for f in F), (name, [f for f in F if not tipo_ok(f)])
        A[name] = max((abs(f[-1]) for f in F), default=0)
        print('classe', name, 'd =', MODELLI[name][0], 'forme non costanti', len(F), 'A =', A[name])
    AD = max(A['DL'], A['DR'], 0)
    NB = {'C1': 2 * (A['C1'] + T), 'C0': 1 * (A['C0'] + T), 'D': 4 * (AD + T)}
    print('riquadri d(A+t):', NB, flush=True)
    jobs = []
    for key in MODELLI['C1'][1]:
        for y in range(NB['C1'] + 1):
            jobs.append(('C1', key, [(y, u) for u in range(NB['C1'] + 1)]))
    for key in MODELLI['C0'][1]:
        jobs.append(('C0', key, [(c,) for c in range(NB['C0'] + 1)]))
    for key in MODELLI['DL'][1]:
        for y in range(NB['D'] + 1):
            jobs.append(('DL', key, [(y, u) for u in range(NB['D'] + 1)]))
    for key in MODELLI['DR'][1]:
        for xp in range(NB['D'] + 1):
            jobs.append(('DR', key, [(xp, x) for x in range(NB['D'] + 1)]))
    for key in MODELLI['U'][1]:
        jobs.append(('U', key, [()]))
    with Pool(npr) as P:
        res = [r for rr in P.imap_unordered(controllo_doppio, jobs, 4) for r in rr]
    disc = [r for r in res if r[3] != r[4]]
    print('modelli valutati', len(res), 'discordanze forme/stringhe', len(disc), flush=True)
    m1, m2 = NF // T, NF * NF // T
    bad = defaultdict(list)
    L, R = defaultdict(set), defaultdict(set)
    for name, key, p, fs, _ in res:
        if name in ('C1', 'C0'):
            if massimo_molt(fs) > m2:
                bad[name].append((key, p, fs))
        elif name == 'U':
            if massimo_molt(fs) > m1:
                bad[name].append((key, p, fs))
        elif name == 'DL':
            L[fs].add(p[1])
        else:
            R[fs].add(p[0])
    for name in ['C1', 'C0']:
        print(name, 'modelli', sum(1 for r in res if r[0] == name), 'non validi', len(bad[name]))
        for b in bad[name][:10]:
            print('    ', name, 'non valido', b[0], b[1])
    print('U modelli', sum(1 for r in res if r[0] == 'U'), 'non validi', len(bad['U']))
    for b in sorted(bad['U']):
        cnt = Counter(v for _, v in b[2])
        print('    U non valido', b[0], 'ordinate', len(b[2]), 'molteplicita', sorted(cnt.values(), reverse=True))
    badD, realD = 0, 0
    for sl, sr in product(L, R):
        if len(sl) < 2 or len(sr) < 2:
            continue
        prod_ = [((a, b), (u + v) % T) for (a, u) in sl for (b, v) in sr]
        if massimo_molt(prod_) > m2:
            badD += 1
            if min(L[sl]) <= max(R[sr]):
                realD += 1
                print('    D realizzabile non valida', sl, sr)
    print('D firme sinistre', len(L), 'destre', len(R), 'coppie non valide', badD, 'realizzabili (u1 <= x\')', realD)
