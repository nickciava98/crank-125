"""k65: il fondo di B senza discesa nella torre e (se c'è) senza CASE sulla classe di M.
1. Forme lineari f(c(k), d(core R)) (8 coordinate mod 5) equidistribuite sull'intero B_fixed(M) = {(k, R)}, per ogni
   M ≤ 19 della classe M ≡ 2, 3, 4 (conteggio esatto, bsearch.table con programma vuoto); intersezione fra le classi.
2. Prova per ogni f candidata: con l'isometria g di ordine 5 del Teorema B(i) per la classe r (k51/pair_isom_good_r.npy,
   in coordinate di reticolo z, x = x0 + Bz), f(gx) − f(x) = f·B(M − I)z + f·Bb (mod 5): se f·B(M − I) ≡ 0 e f·Bb ≢ 0,
   f è equidistribuita sulle coppie di nuclei di ogni totale ≡ r, quindi (fibre del 5-quoziente di R, totale delle coppie
   M − 5|S| ≡ M) su B_fixed(M) per ogni M ≡ r.  [prova: algebra lineare intera esatta]"""
import sys, itertools, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bsearch as BS
L = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/scripts')
_cwd = os.getcwd(); os.chdir(L); sys.path.insert(0, L + '/k51')
import bcrank as BC
os.chdir(_cwd)

alive = {}
for cl, Ms in BS.CLASSES.items():
    cand = None
    for M in sorted(Ms, reverse=True):
        h = BS.table(M, ())
        if cand is None:
            S = np.fft.fftn(h.reshape((5,) * 8)).reshape(-1)
            cand = [int(j) for j in np.where(np.abs(S) < 1e-7 * h.sum())[0] if j]
        cand = [j for j in cand if len(set(np.bincount((BS.C8 @ BS.C8[j]) % 5, weights=h, minlength=5).astype(np.int64).tolist())) == 1]
    alive[cl] = set(cand)
    print(f"M ≡ {cl}: forme equidistribuite su B_fixed(M) per M = {Ms}: {len(cand)}", flush=True)
uni = alive[2] & alive[3] & alive[4]
print(f"comuni alle tre classi: {len(uni)}", flush=True)

# prova con le isometrie del Teorema B(i)
Bmat = {}
for r in (2, 3, 4):
    v = np.load(f'{L}/k51/pair_isom_good_{r}.npy')[0]
    Mz = v[:64].reshape(8, 8); bz = v[64:72]
    f_z, Binv, x0 = BC.PAIR[r]
    Bx = np.rint(np.linalg.inv(Binv)).astype(np.int64)
    Bmat[r] = (Bx, Mz, bz)

def proved(f, r):
    Bx, Mz, bz = Bmat[r]
    lin = (np.array(f) @ Bx @ (Mz - np.eye(8, dtype=np.int64))) % 5
    return not lin.any() and int(np.array(f) @ Bx @ bz) % 5 != 0

for cl in (2, 3, 4):
    pr = [j for j in alive[cl] if proved(BS.C8[j], cl)]
    print(f"M ≡ {cl}: forme provate dall'isometria g_{cl}: {len(pr)} su {len(alive[cl])}", flush=True)
pu = [BS.C8[j].tolist() for j in sorted(uni) if all(proved(BS.C8[j], r) for r in (2, 3, 4))]
print(f"comuni e provate in tutte e tre le classi: {len(pu)}; es. {pu[:6]}", flush=True)
# controllo: la f del Teorema B (Remark rem:C125rule) per ogni classe
fB = {2: (0, 3, 3, 4, 2, 0, 0, 3), 3: (0, 3, 0, 2, 1, 2, 2, 0), 4: (0, 1, 1, 3, 3, 1, 1, 0)}
for r, f in fB.items():
    j = int(np.dot(f, 5 ** np.arange(7, -1, -1)))
    print(f"f del Teorema B, M ≡ {r}: equidistribuita su B_fixed {j in alive[r]}, provata da g_{r} {proved(f, r)}")
