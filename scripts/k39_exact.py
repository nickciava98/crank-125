import numpy as np, sys
POW9 = 5**9
H = np.fromfile(sys.argv[1], dtype=np.uint32).reshape(25, POW9).astype(np.float64)
Hr = H.reshape((25,)+(5,)*9)
F = np.abs(np.fft.fftn(Hr, axes=tuple(range(1,10)))).reshape(25, POW9)
mx = F.max(0)
# global-good: equidist mod 5 globalmente
Fg = np.abs(np.fft.fftn(H.sum(0).reshape((5,)*9))).reshape(POW9)
gg = np.nonzero(Fg < 0.5)[0]; gg = gg[gg!=0]
mxg = mx[gg]
order = np.argsort(mxg)
print("global-good:", len(gg))
print("min per-cella max-magnitude tra i global-good:", mxg.min(), " (0 = within-cell equidist)")
print("10 piu' piccoli:", np.sort(mxg)[:10])
# precompute digit matrix
dig = np.zeros((POW9,9), dtype=np.int64)
tmp = np.arange(POW9)
for k in range(8,-1,-1):
    dig[:,k] = tmp % 5; tmp //= 5
Hint = np.fromfile(sys.argv[1], dtype=np.uint32).reshape(25, POW9).astype(np.int64)
# verifica esatta sui 50 global-good col margine minimo: nessuno equidist in ogni cella
worst = gg[order[:50]]
allbad = True
for idx in worst:
    chi = dig[idx]  # (9,)
    fib = (dig @ chi) % 5  # (POW9,)
    eq_cells = 0
    for C in range(25):
        cnt = np.bincount(fib, weights=Hint[C], minlength=5).astype(np.int64)
        if len(set(cnt.tolist())) == 1:
            eq_cells += 1
    if eq_cells == 25:
        allbad = False
        print("  TROVATO within-cell-equidist esatto a chi idx", idx, chi)
print(f"verifica esatta sui 50 global-good piu' vicini: nessuno equidist in tutte 25 celle = {allbad}")
