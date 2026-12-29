"""k65: controllo positivo al livello 5. Il crank di GKS (ctk.gks_crank) su P_n, n = 24, 49, è una forma lineare
negli atomi di 𝓛_P (cariche c1..c4 del 5-nucleo, famiglia 'c' del quoziente)? Risolve il sistema lineare mod 5 sui
dati e ricontrolla punto per punto."""
import sys, itertools
import numpy as np
import peel
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
import ctk
for n in (24, 49):
    X, y = [], []
    for lam in ctk.parts(n):
        c, Q = ctk.abacus(list(lam), 5)
        Q = tuple(tuple(q) for q in Q)
        f = peel.feats(Q)[12:18] if sum(map(sum, Q)) else [0] * 6
        X.append([x % 5 for x in c[1:]] + f + [1]); y.append(ctk.gks_crank(list(lam), 5))
    X = np.array(X) % 5; y = np.array(y) % 5
    best = None
    for coef in itertools.product(range(5), repeat=5):          # c1..c4 e μ = Σ i|Q_i|, poi costante
        v = (X[:, :4] @ np.array(coef[:4]) + coef[4] * X[:, 5]) % 5
        d = (y - v) % 5
        if len(set(d.tolist())) == 1:
            best = (coef, int(d[0])); break
    print(f"n={n}: {len(y)} partizioni; GKS = a·c + b·μ + cost.: {best}")

# il filtro della ricerca (search.run, programma vuoto, famiglia 'c') contiene la forma di GKS?
sys.argv = ['search.py', 'P', '2', '24', '49']
import search
sizes, nh, common, ex = search.run((), 'c')
i = int(np.where((search.C4 == (0, 1, 3, 1)).all(1))[0][0]); j = 0
print("forma di GKS fra gli zeri comuni del programma vuoto:", (i, j) in set(common), "(l'elenco esatto di search.run si ferma alle prime 20 000 forme in ordine, e la forma di GKS è oltre)")
# conteggio esatto della forma di GKS sul programma vuoto, a ogni n, con gli istogrammi della ricerca
for N in (24, 49):
    tot = np.zeros(5, dtype=np.int64)
    for w in search.weights(N):
        G, F = search.DATA[w]
        T = search.Atab[search.core_size(N, w)][0]
        if not len(T): continue
        hc = np.bincount((T @ np.array((0, 1, 3, 1))) % 5, minlength=5)
        tot += hc * G.shape[1]
    print(f"n={N}: classi della forma di GKS sul programma vuoto (conteggio esatto): {tot.tolist()}")
