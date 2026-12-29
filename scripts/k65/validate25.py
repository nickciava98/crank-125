"""k65 (giro 62, RN-001 di adversarial review): validazione del combinatore PEEL sul passo 5 → 25, con lo stesso menu di azioni
fissato prima (peel.py, modo G: nessun rappresentante canonico, g7 = rotazione dei componenti di Q).
Oggetti della cella di GKS: (κ′, Q), κ′ = γ(κ) 5-nucleo, Q 5-upla qualunque, |κ′| + |Q| = N = 5K + 4 (n = 25K + 24).
Per ogni programma di al più una sbucciatura (8 programmi) si cercano le forme del solo nucleo, a·c(κ′) (624 forme),
equidistribuite sul residuo a N = 4, 9, 14 (conteggio esatto in interi).  Atteso, se il combinatore ritrova la forma di
GKS 25 e di Garvan (rotazione del quoziente, crank del nucleo ridotto): solo il programma (g7,) — residuo = Q costante,
quindi |κ′| ≡ 4 (mod 5) — ammette forme del nucleo, e fra queste c'è il crank di GKS c₂ + 3c₃ + c₄."""
import sys, itertools, pickle
import numpy as np
sys.argv = ['search.py', 'G', '1', '4', '9', '14']
import search as S, peel
out = []
for seq in [()] + [(i,) for i in range(1, 8)]:
    sizes, good = {}, None
    for N in S.NS:
        tot = np.zeros((625, 5), dtype=np.int64)
        size = 0
        for w in S.weights(N):
            G, F = S.DATA[w]
            m = peel.pieces(G, seq) if seq else np.ones(G.shape[1], bool)
            T = S.Atab[S.core_size(N, w)][0]
            if not len(T) or not m.any():
                continue
            size += int(m.sum()) * len(T)
            V = (S.C4 @ T.T) % 5                       # 625 forme x nuclei
            for v in range(5):
                tot[:, v] += (V == v).sum(1) * int(m.sum())
        sizes[N] = size
        ok = {i for i in range(1, 625) if len(set(tot[i].tolist())) == 1}
        good = ok if good is None else good & ok
    gks = int(np.where((S.C4 == (0, 1, 3, 1)).all(1))[0][0])
    line = f"seq={seq}: residuo {sizes}, forme del nucleo equidistribuite a N = 4, 9, 14: {len(good)}; GKS fra queste: {gks in good}"
    print(line, flush=True); out.append(line)
