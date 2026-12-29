import numpy as np, sys
POW9 = 5**9
path = sys.argv[1]
H = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.float64)
sizes = H.sum(1)
print("celle:", len(sizes), "taglie uniche:", sorted(set(sizes.astype(np.int64))), "attesa p(74)/25=", 7089500//25)
# DFT di gruppo su (Z/5)^9 per ogni cella
Hr = H.reshape((25,)+(5,)*9)
F = np.fft.fftn(Hr, axes=tuple(range(1,10)))   # (25, 5^9 dims)
mag = np.abs(F).reshape(25, POW9)
mx = mag.max(0)        # per ogni chi, massimo modulo tra le 25 celle
# chi = 0 escluso (indice 0). Equidist in OGNI cella <=> mx[chi] ~ 0
thr = 0.5
good = np.nonzero(mx < thr)[0]
good = good[good != 0]
print("chi != 0 equidistribuiti in OGNI cella (mod 5, famiglia a.c+b.m):", len(good))
# confronto: equidist GLOBALE mod 5 (somma celle)
Fg = np.fft.fftn(H.sum(0).reshape((5,)*9))
magg = np.abs(Fg).reshape(POW9)
gg = np.nonzero(magg < thr)[0]; gg = gg[gg!=0]
print("chi != 0 equidistribuiti GLOBALMENTE mod 5:", len(gg))
if len(good):
    print("CANDIDATI (indici):", good[:20])
    # decodifica e verifica esatta su interi
    def dec(idx):
        d=[]
        for _ in range(9): d.append(idx%5); idx//=5
        return tuple(reversed(d))  # (c1,c2,c3,c4,m0,m1,m2,m3,m4)
    for idx in good[:20]:
        print("  chi=", dec(idx))
