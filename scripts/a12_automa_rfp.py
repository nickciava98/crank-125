# Punto 2 (RF'): la statistica s_B (celle del Teorema CC, crank GKS letto sulla parola K al posto del rank,
# linguaggio regolare Lam_B al posto delle ordinate) calcolata da un automa finito deterministico che legge la
# parola da destra. Tre controlli:
#   1) automa = definizione per celle (a11) su tutto W_n, n <= NMAX;
#   2) classi di s_B su E_n uguali (conteggio diretto) per gli n dati;
#   3) certificato per ogni n: insiemi di stati raggiunti per somma sigma, fino alla periodicita' della coppia
#      (S_sigma, S_sigma+1); su ogni sigma = 4 mod 5 elenca gli stati finali con cella non valida.
# Uso: a12_automa_rfp.py B NMAX [n ...]
import sys
from collections import Counter
sys.path.insert(0, '.')
from l26_feat import comps
from l33_krev import K, H, BB, split
from a11_rfp_celle import free, refill, inlam, FILLS

B = int(sys.argv[1]) if len(sys.argv) > 1 else 4
RFILL = [tuple(reversed(f)) for f in FILLS]


def kstep(st, c):
    k, r, acc = st
    if c == '2':
        return ((k + 1) % 5, 0, (acc + H[(r + 2 - (k + 1)) % 5]) % 5)
    return (k, (r + 1) % 5, acc)


def kout(st):
    k, r, acc = st
    ones = sum(H[(1 - (k + i)) % 5] for i in range(1, r + 1))
    return (acc + ones + BB[(k + r) % 5]) % 5


def lstep(st, c):
    prev, run, bad = st
    if c == '1':
        return (prev, min(run + 1, B), bad)
    if prev is not None and prev < B and run > prev:
        bad = True
    return (run, 0, bad)


def jstep(js, c):
    return (kstep(js[0], c), lstep(js[1], c))


def jfeed(js, seq):
    for c in seq:
        js = jstep(js, c)
    return js


J0 = ((0, 0, 0), (None, 0, False))


def vmap(V, phase, fn):
    if phase == 0:
        return fn(V)
    if phase == 1:
        return tuple(fn(x) for x in V)
    return tuple(tuple(fn(x) for x in row) for row in V)


def step(st, c):
    sig, probe, phase, V, aR, aL = st
    nsig = (sig + int(c)) % 5
    if probe is None and sig == 0:
        probe = ()
    if probe is None:
        return (nsig, None, phase, vmap(V, phase, lambda x: jstep(x, c)), aR, aL)
    probe = probe + (c,)
    ps = sum(int(x) for x in probe)
    if ps < 4:
        return (nsig, probe, phase, V, aR, aL)
    if ps >= 5:
        return (nsig, None, phase, vmap(V, phase, lambda x: jfeed(x, probe)), aR, aL)
    a = RFILL.index(probe)
    if phase == 0:
        return (nsig, None, 1, tuple(jfeed(V, RFILL[g]) for g in range(5)), a, None)
    if phase == 1:
        return (nsig, None, 2, tuple(tuple(jfeed(V[g], RFILL[f]) for f in range(5)) for g in range(5)), aR, a)
    return (nsig, None, 2, tuple(tuple(jfeed(V[g][aL], RFILL[f]) for f in range(5)) for g in range(5)), aR, a)


S0 = (0, None, 0, J0, None, None)


def members(st):
    sig, probe, phase, V, aR, aL = st
    if phase == 1:
        mem = [((g,), V[g]) for g in range(5)]
        me = (aR,)
    else:
        mem = [((f, g), V[g][f]) for g in range(5) for f in range(5)]
        me = (aL, aR)
    mem = [(key, kout(js[0]), not js[1][2]) for key, js in mem]
    return sorted(mem), me


def valid(st):
    mem, _ = members(st)
    m = len(mem) // 5
    c = Counter(v for _, v, lam in mem if lam)
    return all(x <= m for x in c.values())


def output(st):
    mem, me = members(st)
    m = len(mem) // 5
    c = Counter(v for _, v, lam in mem if lam)
    if any(x > m for x in c.values()):
        return None
    for key, v, lam in mem:
        if key == me and lam:
            return v
    comp = [i for i in range(5) for _ in range(m - c[i])]
    non = [key for key, v, lam in mem if not lam]
    return comp[non.index(me)]


def run(w):
    st = S0
    for c in reversed(w):
        st = step(st, c)
    return st


def s_def(w, n):
    k = (n - 4) // 5
    F = free(w, k)
    G = sorted({F[0], F[-1]})
    base = w
    for j in G:
        base = refill(base, j, '1111')
    mem = [((), base)]
    for j in G:
        mem = [(key + (i,), refill(v, j, f)) for key, v in mem for i, f in enumerate(FILLS)]
    me = tuple(FILLS.index(fill_at(w, j)) for j in G)
    m = len(mem) // 5
    c = Counter(K(v) for _, v in mem if inlam(v, B))
    if any(x > m for x in c.values()):
        return None
    if inlam(w, B):
        return K(w)
    comp = [i for i in range(5) for _ in range(m - c[i])]
    non = sorted(key for key, v in mem if not inlam(v, B))
    return comp[non.index(me)]


def fill_at(w, j):
    s, i = 0, 0
    while s < 5 * j:
        s += int(w[i]); i += 1
    a = i
    while s < 5 * j + 4:
        s += int(w[i]); i += 1
    return w[a:i]


def certificate(maxsig=400):
    layers = [{S0}, set()]
    for c in ('1',):
        layers[1] = {step(S0, '1')}
    seen = {}
    sig = 1
    while True:
        nxt = {step(s, '1') for s in layers[sig]} | {step(s, '2') for s in layers[sig - 1]}
        layers.append(nxt)
        sig += 1
        key = (frozenset(layers[sig - 1]), frozenset(layers[sig]))
        if key in seen:
            return layers, seen[key], sig
        seen[key] = sig
        if sig > maxsig:
            return layers, None, sig


if __name__ == '__main__':
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 19
    for n in range(4, NMAX + 1, 5):
        bad = 0
        for w in comps(n):
            a, d = output(run(w)), s_def(w, n)
            if a != d:
                bad += 1
        print('B', B, 'n', n, 'automa vs definizione: discordanze', bad, flush=True)
    for n in map(int, sys.argv[3:]):
        cnt = Counter()
        for w in comps(n):
            a, b = split(w)
            if all(b[i] <= b[i + 1] for i in range(len(b) - 1)):
                continue
            cnt[output(run(w))] += 1
        print('B', B, 'n', n, 'classi di s_B su E_n', dict(sorted(cnt.items(), key=lambda x: str(x[0]))), flush=True)


def output_tot(st):
    # funzione d'uscita totale (RB-02): 0 dove la cella non e' definita (n non = 4 mod 5, fase 0, cella non valida)
    sig, probe, phase, V, aR, aL = st
    if sig != 4 or probe is not None or phase == 0:
        return 0
    v = output(st)
    return 0 if v is None else v
