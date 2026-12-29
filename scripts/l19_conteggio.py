# Punto 2, Lemma K: per t = 7, 11 esiste un'immersione equivariante a lunghezze esatte e affini, CON scelte (rango).
# iota(l) = F[b t + kappa] . (V senza il prefisso P), V = A(O) . B(Q), |A| = t i, |B| = t m (valori esatti):
#   A = codice per rango delle orbite di beta sui nuclei di t i + r_t, parole che iniziano con 2, prefisso-libero fra i
#       livelli (intestazione unaria del livello); A(O_0) = parola vuota;
#   B = codice per rango dei t-quozienti di m, parole che iniziano con 1; B(vuoto) = parola vuota.
# Il decodificatore legge i = 0 se V inizia con 1. Mostra che il bilancio (Teorema BL) non vale piu' quando il tipo
# della finestra assorbe un prefisso: l'ostacolo per t = 7, 11 e' solo l'assenza di codici A, B senza scelte.
# Uso: l19_conteggio.py t n   (tutte le partizioni di n)
import sys
from collections import defaultdict

sys.path.insert(0, '../ramo-C')
from c1_gks import GKS, abacus, parts  # noqa: E402
from c2_finestra import Window, comps  # noqa: E402
from l12_moduli711 import PAR, prefixes, wv  # noqa: E402

t = int(sys.argv[1])
n = int(sys.argv[2])
r, z = PAR[t]
d = z - 1 - r
N = (n - r) // t
assert n == t * N + r
G = GKS(t, r)
Wd = Window(t, z)
PRE = prefixes(d)
assert len(PRE) * t == len(Wd.F)


def a_words(i):
    if i == 0:
        return ['']
    if t == 7:
        if i == 1:
            return ['22' + w for w in sorted(comps(3))] + ['2122']
        return ['211' + '1' * (i - 2) + '2' + w for w in sorted(comps(6 * i - 4))]
    if i == 1:
        return ['22' + w for w in sorted(comps(7))]
    return ['21' + '1' * (i - 2) + '2' + w for w in sorted(comps(10 * i - 3))]


def b_words(m):
    return [''] if m == 0 else ['1' + w for w in sorted(comps(t * m - 1))]


P = list(parts(n))
# orbite dei nuclei per livello e quozienti per taglia, ordinati: il rango e' la scelta
orb_key = {}
levels = defaultdict(set)
quos = defaultdict(set)
data = []
for lam in P:
    c, Q = abacus(lam, t)
    core = tuple(x for x in lam)  # placeholder, sostituito sotto
    data.append((lam, tuple(c), tuple(Q)))
core_orbit = {}


def core_part(c):
    from c1_gks import unabacus
    return unabacus(list(c), [()] * t, t)


for lam, c, Q in data:
    if c not in core_orbit:
        cp = core_part(c)
        o = [cp]
        x = G.beta(cp)
        while x != cp:
            o.append(x)
            x = G.beta(x)
        key = min(o)
        for y in o:
            core_orbit[tuple(abacus(y, t)[0])] = key
    i = (sum(core_part(c)) - r) // t
    levels[i].add(core_orbit[c])
    quos[sum(map(sum, Q))].add(Q)
A = {}
for i, S in levels.items():
    W = a_words(i)
    assert len(W) >= len(S), ('livello', i, len(W), len(S))
    for k, key in enumerate(sorted(S)):
        A[key] = W[k]
        assert wv(W[k]) == t * i
B = {}
for m, S in quos.items():
    W = b_words(m)
    assert len(W) >= len(S), ('quoziente', m, len(W), len(S))
    for k, Q in enumerate(sorted(S)):
        B[Q] = W[k]
        assert wv(W[k]) == t * m


def iota(lam):
    c, Q = abacus(lam, t)
    c = tuple(c)
    V = A[core_orbit[c]] + B[tuple(Q)]
    assert wv(V) == t * N
    j, v = 0, 0
    while v < d:
        v += 1 if V[j] == '1' else 2
        j += 1
    b = PRE.index(V[:j])
    kap = G.kappa(lam)
    return Wd.F[b * t + kap] + V[j:] + ('1' if v == d + 1 else '')


inv_a = {w: key for key, w in A.items()}
inv_b = {w: Q for Q, w in B.items()}


def split_v(V):
    # lettura di i dalla parola: 1 in testa (o vuota) -> i = 0
    if not V or V[0] == '1':
        return '', V
    for k in range(1, len(V) + 1):
        if V[:k] in inv_a:
            return V[:k], V[k:]
    raise ValueError('nessun codice A')


words = {}
bad = 0
for lam in P:
    w = iota(lam)
    ok = wv(w) == n and Wd.split(w)[0] == ''
    ok &= iota(G.beta(lam)) == Wd.act(w)
    pre, seg, post = Wd.split(w)
    b, kap = divmod(Wd.idx[seg], t)
    V = PRE[b] + post
    if wv(PRE[b]) == d + 1:
        V = PRE[b] + post[1:]
        ok &= post[0] == '1'
    a, rest = split_v(V)
    ok &= rest in inv_b and (inv_a.get(a) if a else min(levels[0])) is not None
    ok &= inv_b.get(rest) == tuple(abacus(lam, t)[1])
    ok &= w not in words
    words[w] = lam
    bad += not ok
print('t =', t, 'n =', n, 'partizioni', len(P), 'parole distinte', len(words), 'errori', bad)
print('livelli: orbite per livello', {i: len(S) for i, S in sorted(levels.items())},
      'capacita\' A', {i: len(a_words(i)) for i in sorted(levels)})
print('ESITO:', 'OK' if bad == 0 and len(words) == len(P) else 'ERRORE')
