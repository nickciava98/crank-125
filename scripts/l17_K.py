# Punto 2, esplorazione: K(c') = orbita di c' + (prima mossa "aggiungi un r-uncino a filo" in un ordine fisso dei fili).
# J(O) = un elemento della fibra K^{-1}(O). Serve K suriettiva sulle orbite: si prova per ogni ordine dei fili.
import itertools
import sys
from collections import defaultdict

from l16_uncino import G, beta_vec, cores_by_size, size, t, r, IMAX


def add_moves(n):
    # mosse inverse di move(., a): n - e_a + e_{a+r}, valide se la taglia cresce di r
    out = []
    s0 = size(n)
    for a in range(t):
        s = (a + r) % t
        m = list(n)
        m[a] -= 1
        m[s] += 1
        if size(m) == s0 + r:
            out.append(a)
    return out


C = cores_by_size(t * IMAX + r)
data = []
for i in range(IMAX + 1):
    src = C.get(t * i + r, [])
    orb = {}
    for n in src:
        if n in orb:
            continue
        o = [n]
        x = beta_vec(n)
        while x != n:
            o.append(x)
            x = beta_vec(x)
        for y in o:
            orb[y] = o[0]
    tgt = C.get(t * i, [])
    moves = {c: add_moves(c) for c in tgt}
    data.append((i, len(set(orb.values())), orb, moves))

orders = list(itertools.permutations(range(t))) if t <= 7 else [tuple((k * s + a0) % t for k in range(t)) for s in range(1, t) for a0 in range(t)]
good = []
for od in orders:
    rank = {a: k for k, a in enumerate(od)}
    ok = True
    for i, no, orb, moves in data:
        hit = set()
        for c, ms in moves.items():
            if not ms:
                continue
            a = min(ms, key=lambda x: rank[x])
            m = list(c)
            m[a] -= 1
            m[(a + r) % t] += 1
            hit.add(orb[tuple(m)])
        if len(hit) < no:
            ok = False
            break
    if ok:
        good.append(od)
print('t =', t, 'i <=', IMAX, ': ordini dei fili con K suriettiva:', len(good), 'su', len(orders))
print(good[:20])
