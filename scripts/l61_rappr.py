# Giro 7 (09/12/2026), punto 2: immersione «per rappresentante». Per ogni beta-orbita O di P_n si sceglie dentro O
# (forma normale, criterio S) un lambda*; iota(lambda) = tau^(kappa(lambda) - kappa(lambda*)) Phi(lambda*), con tau
# l'azione della finestra a primo taglio. E' equivariante; e' iniettiva sse le tau-orbite di Phi(lambda*) sono
# distinte. Conta le collisioni per alcune regole di scelta. Uso: l61_rappr.py t n
import sys, os
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'ramo-C'))
from c1_gks import GKS, parts
from c2_finestra import Window

t, n = int(sys.argv[1]), int(sys.argv[2])
R = {5: 4, 7: 5, 11: 6}[t]
Z = {5: 5, 7: 8, 11: 10}[t]
G = GKS(t, R)
Wd = Window(t, Z)


def phi(l):
    return '1' * l.count(1) + ''.join('2' + '1' * (j - 2) for j in sorted(x for x in l if x >= 2))


def tkey(w):
    pre, seg, post = Wd.split(w)
    b, p = Wd.label(w)
    return (pre, b, post), p


orbits = []
seen = set()
for l in parts(n):
    if l in seen:
        continue
    o = [l]
    for _ in range(t - 1):
        o.append(G.beta(o[-1]))
    seen.update(o)
    orbits.append(o)
print('t', t, 'n', n, 'orbite', len(orbits), flush=True)
info = []
for o in orbits:
    rows = []
    for l in o:
        w = phi(l)
        k, p = tkey(w)
        rows.append(dict(l=l, w=w, key=k, J=len(k[0]), lab=p, parts=len(l), big=l[0]))
    info.append(rows)
# tau-orbite che contengono parole ordinate di piu' beta-orbite
occ = defaultdict(set)
for i, rows in enumerate(info):
    for r in rows:
        occ[r['key']].add(i)
print('tau-orbite toccate', len(occ), 'condivise da >= 2 beta-orbite', sum(1 for v in occ.values() if len(v) > 1))
rules = {
    'max J': lambda r: (r['J'], r['w']),
    'min J': lambda r: (-r['J'], r['w']),
    'max parti': lambda r: (r['parts'], r['w']),
    'min parti': lambda r: (-r['parts'], r['w']),
    'max parte': lambda r: (r['big'], r['w']),
    'lex max w': lambda r: r['w'],
    'lex min w': lambda r: tuple(-ord(c) for c in r['w']),
    'unico nella sua tau-orbita, poi max J': lambda r: (-len(occ[r['key']]), r['J'], r['w']),
}
for name, f in rules.items():
    reps = [max(rows, key=f)['key'] for rows in info]
    c = Counter(reps)
    print('%-40s collisioni %d' % (name, sum(v - 1 for v in c.values())), flush=True)
# esiste un sistema di rappresentanti distinti? (matching)
import itertools
adj = [list({r['key'] for r in rows}) for rows in info]
match = {}
def try_(i, vis):
    for k in adj[i]:
        if k in vis:
            continue
        vis.add(k)
        if k not in match or try_(match[k], vis):
            match[k] = i
            return True
    return False
sys.setrecursionlimit(100000)
ok = sum(try_(i, set()) for i in range(len(adj)))
print('accoppiamento massimo', ok, 'su', len(adj))
# orbite senza un elemento a tau-orbita privata
nopriv = [i for i, rows in enumerate(info) if all(len(occ[r['key']]) > 1 for r in rows)]
print('beta-orbite senza elemento a tau-orbita privata', len(nopriv))
for i in nopriv[:6]:
    print('  orbita', [r['l'] for r in info[i]][:3], '...')
    print('     J', [r['J'] for r in info[i]], 'condivisione', [len(occ[r['key']]) for r in info[i]])
