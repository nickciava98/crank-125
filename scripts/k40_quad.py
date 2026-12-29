"""Riga 14 / 2 / 10 — estensione di L14-lin dalle forme LINEARI a quelle QUADRATICHE
nelle cariche abaco di profondita' 1 (c1..c4, m0..m4) mod 5.

Statistica sufficiente: H[cella][x], x in (Z/5)^9, da k39 (enum esatta a n=74).
Per ogni funzione f: (Z/5)^9 -> Z/5, f e' equidistribuita mod 5 DENTRO ogni cella di
Garvan  <=>  per ogni t in {1,2,3,4} e ogni cella C:  sum_x H[C][x] w^{t f(x)} = 0
(w = e^{2pi i/5}).  Per conteggi reali il coeff t=4 e' il coniugato del t=1 e il t=3 del
t=2; bastano t=1 e t=2.

Testiamo f = L(x) + Q(x), L lineare generica, Q = monomio quadratico x_i x_j (i<=j),
coefficiente 1 (gli altri coeff danno fibre affini-equivalenti, stessa proprieta').
Per Q fissato, tutti i completamenti lineari L si testano insieme con una DFT di gruppo
su (Z/5)^9:  twist H per w^{Q}, DFT -> coeff t=1 a ogni frequenza; twist per w^{2Q},
DFT -> coeff t=2.  Una frequenza (= scelta di L) e' within-cell-good sse |t=1| e |t=2|
~0 in TUTTE le 25 celle.  Ogni sopravvissuto va verificato esatto in interi.

Uso: k40_quad.py H74.bin
"""
import numpy as np, sys, itertools, time

POW9 = 5**9
path = sys.argv[1]
w = np.exp(2j*np.pi/5)

H = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.float64)
Hint = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.int64)
sizes = H.sum(1)
assert len(set(sizes.astype(np.int64))) == 1, "celle non uguali"
cellsz = int(sizes[0])
print(f"n=74: 25 celle da {cellsz} (p/25={7089500//25}); test forme QUADRATICHE a profondita' 1")

# matrice delle cifre: dig[x] = (d0..d8), d0=c1,d1=c2,d2=c3,d3=c4,d4=m0,...,d8=m4
dig = np.zeros((POW9, 9), dtype=np.int64)
tmp = np.arange(POW9)
for k in range(8, -1, -1):
    dig[:, k] = tmp % 5
    tmp //= 5

# indice -> indice con ogni cifra raddoppiata mod 5 (per il coupling t=2: freq 2k)
pw5 = np.array([5**(8-k) for k in range(9)], dtype=np.int64)  # peso posizionale di d_k
dbl_idx = ((dig * 2) % 5 @ pw5).astype(np.int64)

Hr = H.reshape((25,) + (5,) * 9)
axes = tuple(range(1, 10))

def maxmag_over_cells(phase):
    """phase: (POW9,) complex twist w^{tQ}. Ritorna (POW9,) = max_C |DFT(H[C]*phase)|."""
    Ht = Hr * phase.reshape((1,) + (5,) * 9)
    F = np.abs(np.fft.fftn(Ht, axes=axes)).reshape(25, POW9)
    return F.max(0)

labels = ["c1","c2","c3","c4","m0","m1","m2","m3","m4"]
monomials = [(i, j) for i in range(9) for j in range(i, 9)]  # 9 quadrati + 36 misti = 45
print(f"{len(monomials)} monomi quadratici x_i*x_j (i<=j), coeff 1\n")

candidates = []
best_overall = (1e18, None, None)
t0 = time.time()
for (i, j) in monomials:
    Qv = (dig[:, i] * dig[:, j]) % 5            # Q(x) in Z/5
    ph1 = w ** Qv                                 # t=1 twist
    ph2 = w ** ((2 * Qv) % 5)                      # t=2 twist
    T1 = maxmag_over_cells(ph1)                    # indicizzato per frequenza k
    T2 = maxmag_over_cells(ph2)
    # per L corrisp. a freq k (t=1): coupling t=2 alla freq 2k -> T2[dbl_idx[k]]
    S = np.maximum(T1, T2[dbl_idx])
    mmin = float(S.min()); kmin = int(S.argmin())
    good = np.nonzero(S < 1.0)[0]
    tag = f"Q=x_{labels[i]}*x_{labels[j]}"
    flag = ""
    if len(good):
        flag = f"  <-- {len(good)} candidati <1.0"
        candidates.append((i, j, good))
    print(f"{tag:22s} min(max_cell |DFT| t1&t2) = {mmin:10.2f} @freq {kmin:>7d}{flag}")
    if mmin < best_overall[0]:
        best_overall = (mmin, (i, j), kmin)

print(f"\ntempo {time.time()-t0:.0f}s. miglior margine complessivo: {best_overall[0]:.2f} "
      f"(Q=x_{labels[best_overall[1][0]]}*x_{labels[best_overall[1][1]]}, 0 = within-cell equidist)")

# verifica esatta in interi di ogni candidato (f = <a,x> + x_i*x_j)
if candidates:
    print("\n=== VERIFICA ESATTA IN INTERI DEI CANDIDATI ===")
    found = False
    for (i, j, good) in candidates:
        Qv = (dig[:, i] * dig[:, j]) % 5
        for k in good:
            # freq numpy k=-a  => a = -k (per coord).  f(x) = <a,x> + Q(x)
            kd = dig[k]
            a = (-kd) % 5
            fvals = (dig @ a + Qv) % 5
            ok_all = True
            for C in range(25):
                cnt = np.bincount(fvals, weights=Hint[C], minlength=5).astype(np.int64)
                if len(set(cnt.tolist())) != 1:
                    ok_all = False
                    break
            if ok_all:
                found = True
                print(f"  *** TROVATO within-cell-equidist ESATTO: Q=x_{labels[i]}*x_{labels[j]}, a={a.tolist()} ***")
    print(f"candidati confermati esatti: {found}")
else:
    print("\nnessun candidato < 1.0: nessuna forma quadratica a monomio singolo e'"
          " within-cell equidistribuita (margine enorme, cfr. lineare 762).")
