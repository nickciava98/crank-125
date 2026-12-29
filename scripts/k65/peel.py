"""k65 (giro 62, riga 10): linguaggio a sbucciatura 𝓛_P e ricerca cieca della terza coordinata su A₀.

Oggetti di A₀(K): (κ′, Q), κ′ 5-nucleo, Q 5-upla di partizioni nel rappresentante canonico della collana
(μ(Q) = Σ i|Q_i| ≡ 0, ben definito perché 5 ∤ |Q|), |κ′| + |Q| = N = 5K + 4.  In modo 'P' (controllo al livello 5):
(κ, Q) qualunque con |κ| + 5|Q| = n, nessuna collana.

Menu di azioni di ℤ/5 sul solo Q (ognuna seguita dal rappresentante canonico in modo A₀):
  g1 ruota il vettore di molteplicità della taglia più piccola
  g2 ruota il vettore della taglia più piccola con vettore non costante
  g3 ruota il vettore della taglia più grande
  g4 ruota il vettore della taglia più grande con vettore non costante
  g5 ruota il primo 5-quoziente iterato non costante della parte diagonale π (Q = T ⊕ diag(π))
  g6 ruota il 5-quoziente (livello 1) di π, se non costante
  g7 ruota i componenti di Q (solo in modo 'P'; in modo A₀ è l'identità sulle collane)
Un programma è una sequenza (g_{i1}, …, g_{id}) e una forma lineare finale: il pezzo j sono gli x fuori dai pezzi
precedenti la cui orbita sotto g_{ij} ha 5 elementi tutti fuori dai pezzi precedenti (unione di orbite libere: la
posizione nell'orbita dal minimo è equidistribuita, senza scelte); sul residuo una forma ℤ/5-lineare negli atomi.
Atomi (famiglie, 6 coordinate di Q più le cariche c1..c4 del nucleo):
  'a' taglia più piccola con vettore non costante (o la più piccola): (s, k, m1, m2, m3, m4), m = v − min v, k = Σ m
  'b' la stessa cosa per la taglia più grande con vettore non costante
  'c' momenti dei componenti: (|Q|, Σ i|Q_i|, Σ i²|Q_i|, Σ i³|Q_i|, #taglie distinte, #parti)
"""
import sys, os, itertools
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
import ctk

NACT = 7


def mu(Q):
    return sum(i * sum(q) for i, q in enumerate(Q)) % 5


def rot(Q, c):
    return tuple(Q[(i - c) % 5] for i in range(5))


def canon(Q):
    for c in range(5):
        R = rot(Q, c)
        if mu(R) == 0:
            return R
    raise ValueError


def mults(Q):
    sizes = sorted({x for q in Q for x in q})
    return {s: [q.count(s) for q in Q] for s in sizes}


def from_mults(M):
    return tuple(tuple(sorted([s for s in M for _ in range(M[s][i])], reverse=True)) for i in range(5))


def rot_vec(Q, s):
    M = mults(Q)
    v = M[s]
    M[s] = [v[(i - 1) % 5] for i in range(5)]
    return from_mults(M)


def diag(Q):
    M = mults(Q)
    T, pi = {}, []
    for s, v in M.items():
        d = min(v)
        pi += [s] * d
        if d:
            M[s] = [x - d for x in v]
    return {s: v for s, v in M.items() if any(v)}, tuple(sorted(pi, reverse=True))


def add_diag(T, pi):
    M = {s: list(v) for s, v in T.items()}
    for s in pi:
        M.setdefault(s, [0] * 5)
        M[s] = [x + 1 for x in M[s]]
    return from_mults(M)


def rot_iter(R):
    """rotazione del primo 5-quoziente iterato non costante di R; None se la torre è costante."""
    c, S = ctk.abacus(list(R), 5)
    S = [tuple(x) for x in S]
    if len(set(S)) > 1:
        return ctk.from_abacus(c, rot(S, 1), 5)
    if not S[0]:
        return None
    sub = rot_iter(S[0])
    if sub is None:
        return None
    return ctk.from_abacus(c, [sub] * 5, 5)


def rot_lev1(R):
    c, S = ctk.abacus(list(R), 5)
    S = [tuple(x) for x in S]
    if len(set(S)) > 1:
        return ctk.from_abacus(c, rot(S, 1), 5)
    return None


def act(Q, i, mode):
    """g_i(Q); restituisce Q se l'azione non è definita/è banale."""
    M = mults(Q)
    sizes = sorted(M)
    nonc = [s for s in sizes if len(set(M[s])) > 1]
    R = None
    if i == 1 and sizes:
        R = rot_vec(Q, sizes[0])
    elif i == 2 and nonc:
        R = rot_vec(Q, nonc[0])
    elif i == 3 and sizes:
        R = rot_vec(Q, sizes[-1])
    elif i == 4 and nonc:
        R = rot_vec(Q, nonc[-1])
    elif i in (5, 6):
        T, pi = diag(Q)
        if pi:
            p2 = rot_iter(pi) if i == 5 else rot_lev1(pi)
            if p2 is not None:
                R = add_diag(T, p2)
    elif i == 7:
        R = rot(Q, 1)
    if R is None:
        return Q
    return canon(R) if mode == 'A' else R


def feats(Q):
    M = mults(Q)
    sizes = sorted(M)
    nonc = [s for s in sizes if len(set(M[s])) > 1]
    out = []
    for s in ((nonc or sizes)[0], (nonc or sizes)[-1]):
        v = M[s]
        d = min(v)
        m = [x - d for x in v]
        out += [s % 5, sum(m) % 5] + [x % 5 for x in m[1:]]
    sz = [sum(q) for q in Q]
    out += [sum(sz) % 5] + [sum(i ** e * sz[i] for i in range(5)) % 5 for e in (1, 2, 3)]
    out += [len(sizes) % 5, sum(len(q) for q in Q) % 5]
    return out


def enc(Q):
    return b'|'.join(bytes(q) for q in Q)


def tuples_first(w, q0):
    """5-uple di peso w con primo componente q0."""
    def rec(i, left):
        if i == 4:
            for p in ctk.parts(left):
                yield (tuple(p),)
            return
        for a in range(left + 1):
            for p in ctk.parts(a):
                for rest in rec(i + 1, left - a):
                    yield (tuple(p),) + rest
    for rest in rec(1, w - sum(q0)):
        yield (q0,) + rest


def work(task):
    w, q0, mode = task
    keys, nxt, F = [], [[] for _ in range(NACT)], []
    for Q in tuples_first(w, q0):
        if mode == 'A' and mu(Q):
            continue
        keys.append(enc(Q))
        for i in range(1, NACT + 1):
            nxt[i - 1].append(enc(act(Q, i, mode)))
        F.append(feats(Q))
    return keys, nxt, F


def build_weight(w, mode, pool):
    tasks = [(w, tuple(p), mode) for a in range(w + 1) for p in ctk.parts(a)]
    keys, nxt, F = [], [[] for _ in range(NACT)], []
    for k, n, f in pool.imap(work, tasks, chunksize=4):
        keys += k
        F += f
        for i in range(NACT):
            nxt[i] += n[i]
    K = np.array(keys, dtype='S64')
    order = np.argsort(K)
    Ks = K[order]
    G = np.zeros((NACT, len(K)), dtype=np.int64)
    for i in range(NACT):
        A = np.array(nxt[i], dtype='S64')
        pos = np.searchsorted(Ks, A)
        assert (Ks[pos] == A).all()
        G[i] = order[pos]
    return G, np.array(F, dtype=np.int8)


def pieces(G, seq):
    """maschera del residuo dopo la sbucciatura con la sequenza seq (indici 1..NACT)."""
    n = G.shape[1]
    out = np.zeros(n, dtype=bool)          # già in un pezzo
    for i in seq:
        g = G[i - 1]
        orb = [np.arange(n)]
        for _ in range(4):
            orb.append(g[orb[-1]])
        back = g[orb[-1]]
        assert (back == orb[0]).all(), f"g{i} non ha ordine 5"
        O = np.stack(orb)                                   # 5 x n
        free = np.ones(n, dtype=bool)
        for a in range(5):
            for b in range(a + 1, 5):
                free &= O[a] != O[b]
        clean = ~out[O].any(axis=0)
        out |= free & clean
    return ~out
