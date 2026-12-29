"""k65: ricerca cieca in 𝓛_P (vedi peel.py). Uso: python3 search.py MODE NPROC N1 N2 ...
MODE 'A': A₀(K) con N = 5K + 4 (bersagli K ≡ 2, 3, 4; controlli negativi K ≡ 0, 1).
MODE 'P': controllo al livello 5, oggetti (κ, Q) con |κ| + 5|Q| = n, n = N.
MODE 'G': il passo 5 → 25 (validazione, RN-001 del giro 62): oggetti (κ′, Q), κ′ = γ(κ) 5-nucleo, Q 5-upla QUALUNQUE
(nessuna collana), |κ′| + |Q| = N = 5K + 4 (n = 25K + 24: la cella di GKS fissa l'indice θ_i, γ è 5-a-1 sui nuclei di
5s + 4); stesso menu di azioni (senza rappresentante canonico) e stessi atomi.
Per ogni programma (sequenza di ≤ 3 azioni distinte, famiglia di atomi) stampa: residuo, forme equidistribuite sul
residuo a ogni N (filtro in virgola mobile, poi conteggio esatto in interi), forme comuni a tutti gli N."""
import sys, itertools, pickle, os
import numpy as np
import multiprocessing as mp
mp.set_start_method("fork")
from multiprocessing import Pool
import peel
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
import ctk

MODE = sys.argv[1]; NP = int(sys.argv[2]); NS = [int(x) for x in sys.argv[3:]]
FAM = {'a': slice(0, 6), 'b': slice(6, 12), 'c': slice(12, 18)}
ACTS = [1, 2, 3, 4, 5, 6] if MODE == 'A' else [1, 2, 3, 4, 5, 6, 7]
NMAX = max(NS)
W5 = np.exp(2j * np.pi / 5)
C4 = np.array(list(itertools.product(range(5), repeat=4)))
C6 = np.array(list(itertools.product(range(5), repeat=6)))

cores = ctk.cores_upto(5, NMAX)
def core_tab(s):
    return np.array([c[1:] for sz, c in cores if sz == s], dtype=np.int64).reshape(-1, 4)

def weights(N):
    if MODE == 'A':
        return [w for w in range(1, N + 1) if w % 5]
    if MODE == 'G':
        return list(range(0, N + 1))
    return [w for w in range(0, N // 5 + 1) if (N - 5 * w) >= 0]

def core_size(N, w):
    return N - w if MODE in 'AG' else N - 5 * w

cache = f'data_{MODE}_{NMAX}.pkl'
allw = sorted({w for N in NS for w in weights(N)})
if os.path.exists(cache):
    DATA = pickle.load(open(cache, 'rb'))
else:
    DATA = {}
    with Pool(NP) as pool:
        for w in allw:
            if w == 0:
                DATA[w] = (np.zeros((peel.NACT, 1), dtype=np.int64), np.array([peel.feats(((),) * 5)] if False else [[0] * 18], dtype=np.int8))
                continue
            DATA[w] = peel.build_weight(w, MODE, pool)
            print(f"peso {w}: {DATA[w][0].shape[1]} oggetti Q", flush=True)
    pickle.dump(DATA, open(cache, 'wb'))

# A[s]: 625 somme di caratteri sui nuclei di taglia s; Hc[s]: tavola (nuclei x 4)
Atab = {}
for N in NS:
    for w in weights(N):
        s = core_size(N, w)
        if s not in Atab:
            T = core_tab(s)
            Atab[s] = (T, (W5 ** ((C4 @ T.T) % 5)).sum(axis=1) if len(T) else np.zeros(625, complex))

def hist6(F, mask):
    h = np.zeros((5,) * 6, dtype=np.int64)
    np.add.at(h, tuple(F[mask].T.astype(np.int64)), 1)
    return h

def hist4(T):
    h = np.zeros((5,) * 4, dtype=np.int64)
    np.add.at(h, tuple((T % 5).T), 1)
    return h

def run(seq, fam):
    """somme di caratteri in virgola mobile per il filtro; istogrammi interi per il conteggio esatto."""
    res, sizes, H = {}, {}, {}
    for N in NS:
        S = np.zeros((625, 15625), complex)
        size, HN = 0, []
        for w in weights(N):
            G, F = DATA[w]
            m = peel.pieces(G, seq) if seq else np.ones(G.shape[1], bool)
            T, A = Atab[core_size(N, w)]
            if not m.any() or not len(T):
                continue
            size += int(m.sum()) * len(T)
            h = hist6(F[:, FAM[fam]], m)
            S += np.outer(A, np.conj(np.fft.fftn(h)).reshape(-1))
            HN.append((hist4(T).reshape(-1), h.reshape(-1)))
        sizes[N], H[N] = size, HN
        z = np.argwhere(np.abs(S) < 1e-7 * max(size, 1))
        res[N] = {(int(i), int(j)) for i, j in z if (i, j) != (0, 0)}
    common = sorted(set.intersection(*res.values())) if res else []
    ex = []
    for (i, j) in common[:20000]:
        va, vb = (C4 @ C4[i]) % 5, (C6 @ C6[j]) % 5
        ok = True
        for N in NS:
            tot = np.zeros(5, dtype=np.int64)
            for h4, h6 in H[N]:
                hc = np.bincount(va, weights=h4, minlength=5).astype(np.int64)
                hq = np.bincount(vb, weights=h6, minlength=5).astype(np.int64)
                for u in range(5):
                    tot += hc[u] * np.roll(hq, u)
            if len(set(tot.tolist())) != 1:
                ok = False
                break
        if ok:
            ex.append((C4[i].tolist(), C6[j].tolist()))
    return sizes, {N: len(v) for N, v in res.items()}, common, ex

if __name__ == '__main__':
    out = []
    seqs = [()] + [s for d in (1, 2, 3) for s in itertools.permutations(ACTS, d)]
    for seq in seqs:
        for fam in 'abc':
            sizes, nh, common, ex = run(seq, fam)
            line = f"seq={seq} fam={fam} residuo={sizes} zeri={nh} comuni={len(common)} esatti={len(ex)}"
            if ex:
                line += f" es. {ex[:3]}"
            print(line, flush=True)
            out.append((seq, fam, sizes, nh, len(common), ex))
    pickle.dump(out, open(f'search_{MODE}_{"_".join(map(str, NS))}.pkl', 'wb'))
