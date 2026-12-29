# Punto 3 (oltre le mappe affini): Teorema O' sulle azioni che conservano il profilo di un raggruppamento.
# sigma = raggruppamento dei sei nuclei (mu, d0..d4) in >= 2 blocchi; profilo di x = multinsieme dei totali dei blocchi.
# Un'azione libera di (Z/5)^2 su D che conserva il profilo (i blocchi possono scambiarsi) ha ogni classe di profilo
# dentro D di peso multiplo di 25. Peso di un vettore di taglie s = prod a5(s_i) (numero di 6-uple), qui mod 25.
# Domini: il residuo (12 classi), ognuna delle 12 classi, tutte le 6-uple di taglia N.
# Uso: run scripts/l14_profili 24,49,74
import itertools
import sys

import numpy as np

sys.argv = [sys.argv[0], '199'] + sys.argv[1:]
src = open('l13_blocchi_esatti.py').read()
exec(src[:src.index('MASKS = ')])
sys.argv = sys.argv[:1] + sys.argv[2:]

Ns = [int(a) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [24, 49]


def all_vectors(N):
    # tutte le composizioni di N in 6 parti >= 0, come array (stelle e barre)
    out = []
    for bars in itertools.combinations(range(N + 5), 5):
        prev = -1
        row = []
        for b in bars:
            row.append(b - prev - 1)
            prev = b
        row.append(N + 5 - prev - 1)
        out.append(row)
    return np.array(out, dtype=np.int64)


allok = True
for N in Ns:
    X = all_vectors(N)
    A = np.array([a5[s] % 25 for s in range(N + 1)], dtype=np.int64)
    W = np.ones(len(X), dtype=np.int64)
    for k in range(6):
        W = (W * A[X[:, k]]) % 25
    P = np.stack([(X[:, 2 * k] + X[:, 2 * k + 1]) % 5 for k in range(3)], axis=1)
    code = P[:, 0] * 25 + P[:, 1] * 5 + P[:, 2]
    good = (P >= 2).sum(axis=1)
    cls_codes = [p[0] * 25 + p[1] * 5 + p[2] for p in classes]
    domains = [('tutte le 6-uple', np.ones(len(X), dtype=bool)), ('residuo', good == 1)]
    domains += [('classe %s' % (p,), code == c) for p, c in zip(classes, cls_codes)]
    assert domains[1][1].sum() == sum(d[1].sum() for d in domains[2:])
    print('N =', N, ': vettori di taglie', len(X), '; nel residuo', int(domains[1][1].sum()))
    failed = {name: [] for name, _ in domains}
    for g in GROUPINGS:
        T = np.stack([X[:, b].sum(axis=1) for b in g], axis=1)
        T.sort(axis=1)
        key = np.zeros(len(X), dtype=np.int64)
        for j in range(T.shape[1]):
            key = key * (N + 1) + T[:, j]
        for name, mask in domains:
            k, inv = np.unique(key[mask], return_inverse=True)
            s = np.bincount(inv, weights=W[mask], minlength=len(k)).astype(np.int64) % 25
            if not s.any():
                failed[name].append(g)
    for name, _ in domains:
        if name != 'tutte le 6-uple' and failed[name]:
            allok = False
        print('  dominio', name, ': raggruppamenti senza classe di profilo di peso non multiplo di 25:',
              failed[name] if failed[name] else 'nessuno')
    # coerenza: sulle parti chiuse (almeno due coppie buone) il raggruppamento a coppie non e' escluso
    closed = good >= 2
    T = np.stack([X[:, [0, 1]].sum(axis=1), X[:, [2, 3]].sum(axis=1), X[:, [4, 5]].sum(axis=1)], axis=1)
    key = (T[:, 0] * (N + 1) + T[:, 1]) * (N + 1) + T[:, 2]
    k, inv = np.unique(key[closed], return_inverse=True)
    s = np.bincount(inv, weights=W[closed], minlength=len(k)).astype(np.int64) % 25
    print('  parti chiuse (>= 2 coppie buone): livelli a coppie (ordinati) tutti multipli di 25:', not s.any(),
          '(', len(k), 'livelli )')
    sys.stdout.flush()
print('TUTTO OK' if allok else 'ESITO NEGATIVO')
