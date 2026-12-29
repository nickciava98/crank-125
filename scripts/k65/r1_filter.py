"""k65: filtro dei candidati della ricerca cieca (search_A_14_19.pkl) sui K più grandi, per i programmi il cui residuo
è R₁ = {(κ′, n, k, m, π)} (collana di una taglia n con k parti, π qualunque, |κ′| + nk + 5|π| = N = 5K + 4, 5 ∤ nk).
Conteggio esatto in interi, senza enumerare A₀: nuclei per taglia, collane per k, π per taglia e numero di taglie
distinte.  Gli atomi sono quelli di peel.feats ristretti a R₁:
  famiglie a, b: (n, k, m1, m2, m3, m4);  famiglia c: (nk, 0, n·Σi²m, n·Σi³m, #taglie distinte di π ∪ {n}, k).
Controllo interno: a K = 2, 3 i residui e le leggi coincidono con quelli della ricerca (A₀ enumerato).
Uso: python3 r1_filter.py K1 K2 ..."""
import sys, pickle, itertools
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/scripts/k62'))
import ctk
from r1_lin import necklace_reps

KS = [int(x) for x in sys.argv[1:]]
C4 = np.array(list(itertools.product(range(5), repeat=4)))
C6 = np.array(list(itertools.product(range(5), repeat=6)))
NMAX = 5 * max(KS) + 4
cores = ctk.cores_upto(5, NMAX)
coreH = {}
for s, c in cores:
    coreH.setdefault(s, np.zeros(625, dtype=np.int64))
    coreH[s][int(np.dot(np.array(c[1:]) % 5, [125, 25, 5, 1]))] += 1
pis = {r: [set(p) for p in ctk.parts(r)] for r in range(max(KS) + 1)}
reps = {}

def tables(K, fam):
    """lista di (istogramma nuclei 625, istogramma atomi 15625) per R₁(K)."""
    N = 5 * K + 4
    out = []
    for n in range(1, N + 1):
        for k in range(1, N // n + 1):
            if (n * k) % 5 == 0:
                continue
            if k not in reps:
                reps[k] = necklace_reps(k)
            for r in range((N - n * k) // 5 + 1):
                s = N - n * k - 5 * r
                if s not in coreH:
                    continue
                dh = np.bincount([len(p | {n}) % 5 for p in pis[r]], minlength=5)
                Mk = np.array(reps[k]) % 5
                if fam in 'ab':
                    idx = (n % 5) * 3125 + (k % 5) * 625 + Mk[:, 1] * 125 + Mk[:, 2] * 25 + Mk[:, 3] * 5 + Mk[:, 4]
                    h = np.bincount(idx, minlength=15625).astype(np.int64) * len(pis[r])
                else:
                    ii = np.arange(5)
                    M2 = (Mk @ (ii ** 2)) % 5; M3 = (Mk @ (ii ** 3)) % 5
                    base = ((n * k) % 5) * 3125 + ((n * M2) % 5) * 125 + ((n * M3) % 5) * 25 + (k % 5)
                    h = np.zeros(15625, dtype=np.int64)
                    for d in range(5):
                        if dh[d]:
                            h += np.bincount(base + 5 * d, minlength=15625).astype(np.int64) * int(dh[d])
                out.append((coreH[s], h))
    return out

def equi(T, a, b):
    va, vb = (C4 @ np.array(a)) % 5, (C6 @ np.array(b)) % 5
    tot = np.zeros(5, dtype=np.int64)
    for h4, h6 in T:
        hc = np.bincount(va, weights=h4, minlength=5).astype(np.int64)
        hq = np.bincount(vb, weights=h6, minlength=5).astype(np.int64)
        for u in range(5):
            tot += hc[u] * np.roll(hq, u)
    return len(set(tot.tolist())) == 1, int(tot.sum())

if __name__ == '__main__':
    res = pickle.load(open('search_A_14_19.pkl', 'rb'))
    cand = {}
    for seq, fam, sizes, nh, nc, ex in res:
        if ex:
            cand.setdefault((fam, sizes[19]), set()).update((tuple(a), tuple(b)) for a, b in ex)
    for (fam, sz), forms in sorted(cand.items()):
        print(f"famiglia {fam}, residuo a K=3: {sz}, candidati {len(forms)}", flush=True)
        if sz != 22625:
            print("  residuo diverso da R₁: non trattato qui", flush=True)
            continue
        alive = sorted(forms)
        for K in KS:
            T = tables(K, fam)
            keep = []
            for a, b in alive:
                ok, size = equi(T, a, b)
                if ok:
                    keep.append((a, b))
            print(f"  K={K} (n={25 * K + 24}): |R₁| = {size}, restano {len(keep)} su {len(alive)}", flush=True)
            alive = keep
        print(f"  superstiti: {alive}", flush=True)
        for K in (0, 1, 5, 6):
            T = tables(K, fam)
            print(f"  controllo negativo K={K} (n={25 * K + 24}, K ≡ 0, 1 mod 5): equidistribuite {sum(equi(T, a, b)[0] for a, b in alive)} su {len(alive)}", flush=True)
        pickle.dump(alive, open(f'r1_filter_{fam}.pkl', 'wb'))
