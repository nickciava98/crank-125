# Punto 2 (RF'): certificato per ogni n della validita' delle celle di s_B (a12). Automa quoziente, esatto per la
# validita': (i) acc di tutte le varianti traslato in modo che la prima variante abbia acc = 0 (la validita' non
# cambia per traslazione comune dei valori di K); (ii) una variante uscita da Lam_B si normalizza a uno stato pozzo
# (resta fuori, il suo K non conta); (iii) il riempimento reale di R si scarta a fase 2 (serve solo all'uscita); a fase 1
# lo stato tiene in aL l'indice del riempimento di R, che nessuna transizione legge (RN-002 del 14/12).
# Lo stato porta anche cap = min(sigma, CAP). Visita in ampiezza di tutti gli stati raggiungibili; per ogni stato
# finale con sigma = 4 mod 5 controlla la validita' e registra il piu' piccolo cap con cella non valida.
# Uso: a13_certificato_rfp.py B CAP
import sys
from collections import Counter
sys.argv = sys.argv[:1] + sys.argv[1:]
B = int(sys.argv[1]); CAP = int(sys.argv[2])
sys.path.insert(0, '.')
import a12_automa_rfp as A
A.B = B
from a12_automa_rfp import kstep, kout, lstep, RFILL

SINK = None


def jstep(js, c):
    if js is SINK:
        return SINK
    l = lstep(js[1], c)
    if l[2]:
        return SINK
    return (kstep(js[0], c), l)


def jfeed(js, seq):
    for c in seq:
        js = jstep(js, c)
    return js


def flat(V, phase):
    if phase == 0:
        return [V]
    if phase == 1:
        return list(V)
    return [x for row in V for x in row]


def norm(V, phase):
    xs = [x for x in flat(V, phase) if x is not SINK]
    if not xs:
        return V
    a0 = xs[0][0][2]
    f = lambda x: x if x is SINK else ((x[0][0], x[0][1], (x[0][2] - a0) % 5), x[1])
    if phase == 0:
        return f(V)
    if phase == 1:
        return tuple(f(x) for x in V)
    return tuple(tuple(f(x) for x in row) for row in V)


def vmap(V, phase, fn):
    if phase == 0:
        return fn(V)
    if phase == 1:
        return tuple(fn(x) for x in V)
    return tuple(tuple(fn(x) for x in row) for row in V)


def step(st, c):
    cap, sig, probe, phase, V, aL = st
    ncap = min(cap + int(c), CAP)
    nsig = (sig + int(c)) % 5
    if probe is None and sig == 0:
        probe = ()
    if probe is None:
        return (ncap, nsig, None, phase, norm(vmap(V, phase, lambda x: jstep(x, c)), phase), aL)
    probe = probe + (c,)
    ps = sum(int(x) for x in probe)
    if ps < 4:
        return (ncap, nsig, probe, phase, V, aL)
    if ps >= 5:
        return (ncap, nsig, None, phase, norm(vmap(V, phase, lambda x: jfeed(x, probe)), phase), aL)
    a = RFILL.index(probe)
    if phase == 0:
        nV, nph = tuple(jfeed(V, RFILL[g]) for g in range(5)), 1
    elif phase == 1:
        nV, nph = tuple(tuple(jfeed(V[g], RFILL[f]) for f in range(5)) for g in range(5)), 2
    else:
        nV, nph = tuple(tuple(jfeed(V[g][aL], RFILL[f]) for f in range(5)) for g in range(5)), 2
    return (ncap, nsig, None, nph, norm(nV, nph), a)


def valid(st):
    cap, sig, probe, phase, V, aL = st
    xs = flat(V, phase)
    m = len(xs) // 5
    c = Counter(kout(x[0]) for x in xs if x is not SINK)
    return all(v <= m for v in c.values())


if __name__ == '__main__':
    S0 = (0, 0, None, 0, ((0, 0, 0), (None, 0, False)), None)
    seen = {S0}
    frontier = [S0]
    badcap = Counter()
    nfinal = Counter()
    while frontier:
        nf = []
        for s in frontier:
            for c in '12':
                t = step(s, c)
                if t not in seen:
                    seen.add(t)
                    nf.append(t)
        frontier = nf
        print('stati', len(seen), 'frontiera', len(frontier), flush=True)
    assert not [s for s in seen if s[1] == 4 and s[2] is None and s[3] == 0], 'final state without free block'
    for s in seen:
        if s[1] == 4 and s[2] is None and s[3] >= 1:
            nfinal[s[0]] += 1
            if not valid(s):
                badcap[s[0]] += 1
    print('B', B, 'CAP', CAP, 'stati raggiungibili', len(seen))
    print('stati finali (sigma = 4 mod 5) per cap:', dict(sorted(nfinal.items())))
    print('stati finali con cella non valida per cap:', dict(sorted(badcap.items())))
    print('ESITO:', 'nessuna cella non valida per sigma >= %d' % CAP if badcap[CAP] == 0 else 'CELLE NON VALIDE con sigma >= %d' % CAP)
