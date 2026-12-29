"""k51: forme Z/5-lineari su A_0 = {(k', Q): |k'| + |Q| = N, 5 ∤ |Q|, mu(Q) = sum i|Q_i| = 0 mod 5} (Teorema AB).
Coordinate (10): sul nucleo k' (5-nucleo): c1 di GKS, l(k'), rank(k'), |k'|; sulla 5-upla Q: S_rank = sum rank(Q_i),
S_crank = sum crank(Q_i), S_l = sum l(Q_i), I_rank = sum i rank(Q_i), I_crank = sum i crank(Q_i), I_l = sum i l(Q_i)
(tutte mod 5; le I sono ben definite perche' su A_0 il rappresentante della collana e' fissato da mu = 0).
Legge congiunta esatta per convoluzione (componente per componente, trasformata su (Z/5)^7), poi DFT su (Z/5)^10:
la forma a e' equidistribuita sse F(k a) = 0 per k = 1..4. Controllo: totale = |A_0| di k51/scomp.py; le forme
sopravvissute si ricontrollano in interi. Uso: a0_dft.py N  (N = (n-4)/5: 14 per n = 74, 19 per 99, 24 per 124)."""
import sys, itertools
import numpy as np
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk
N = int(sys.argv[1]); CTRL = len(sys.argv) > 2  # controllo positivo: insieme di tutte le 5-uple (5 |A_0|), coordinata mu al posto di I_l
# componente: h1[s] su (rank, crank, l) mod 5
h1 = np.zeros((N + 1, 5, 5, 5), np.int64)
for s in range(N + 1):
    for l in ctk.parts(s):
        l = list(l); h1[s, ctk.rank(l) % 5, ctk.ag_crank(l) % 5, len(l) % 5] += 1
# coordinate della 5-upla: (S_rank, S_crank, S_l, I_rank, I_crank, I_l, mu)
sh = (5,) * 7
FT = [np.ones(sh, complex)] + [np.zeros(sh, complex) for _ in range(N)]  # prodotto vuoto: delta in 0 a taglia 0
for i in range(5):
    comp = []
    for s in range(N + 1):
        a = np.zeros(sh, np.int64)
        for r, c, l in itertools.product(range(5), repeat=3):
            v = h1[s, r, c, l]
            if v: a[r, c, l, (i * r) % 5, (i * c) % 5, (i * l) % 5, (i * s) % 5] += v
        comp.append(np.fft.fftn(a))
    new = [np.zeros(sh, complex) for _ in range(N + 1)]
    for w in range(N + 1):
        for s in range(w + 1):
            new[w] += FT[w - s] * comp[s]
    FT = new
HQ = {}
for w in range(1, N + 1):
    if w % 5 == 0: continue
    a = np.rint(np.fft.ifftn(FT[w]).real).astype(np.int64)
    HQ[w] = a[..., 0] if not CTRL else a.sum(5)  # mu = 0; controllo: tutte le mu, I_l sostituita da mu
# nucleo: (c1, l, rank, size) mod 5 per taglia
HC = {}
for size, c in ctk.cores_upto(5, N):
    k = list(ctk.from_abacus(list(c), [()] * 5, 5)); r = ctk.rvec(k, 5)
    key = ((2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5, len(k) % 5, ctk.rank(k) % 5, size % 5)
    HC.setdefault(size, np.zeros((5,) * 4, np.int64))[key] += 1
H = np.zeros((5,) * 10, np.int64)
for m, hc in HC.items():
    w = N - m
    if w in HQ:
        H += np.multiply.outer(hc, HQ[w])
if not CTRL:
    import itertools as _it
    PM = np.array([H.sum(axis=tuple(k for k in range(10) if k not in pr)).reshape(25) for pr in _it.combinations(range(10), 2)])
    np.save(f"k51/a0_pair_marg_{N}.npy", PM)  # pair_marg: 45 coppie x 25 valori
tot = int(H.sum()); print(f"N={N} (n={5 * N + 4}): |A_0| = {tot}", flush=True)
F = np.fft.fftn(H.astype(float))
mag = np.abs(F).reshape(-1)
idx = np.array(list(itertools.product(range(5), repeat=10)), dtype=np.int64)
lin = lambda A: (A * (5 ** np.arange(9, -1, -1))).sum(-1)
zero = mag < 1e-6 * max(1.0, tot)
ok = np.ones(len(idx), bool); ok[0] = False
for k in range(1, 5):
    ok &= zero[lin((k * idx) % 5)]
print(f"forme lineari (a != 0) equidistribuite su A_0: {int(ok.sum())} su {5 ** 10 - 1}")
# margine
mm = np.full(len(idx), np.inf)
for k in range(1, 5): pass
surv = idx[ok]; G = np.indices((5,) * 10).reshape(10, -1).T; Hf = H.reshape(-1); true = []
for j, a in enumerate(surv):
    cnt = np.bincount((G @ a) % 5, weights=Hf, minlength=5).astype(np.int64)
    if len(set(cnt.tolist())) == 1: true.append(a)
    if j < 6: print("  ricontrollo esatto", a.tolist(), cnt.tolist())
print(f"dopo il ricontrollo esatto in interi: {len(true)} equidistribuite")
surv = np.array(true)
np.save(f"k51/a0_ok_{N}{'_ctrl' if CTRL else ''}.npy", surv)
