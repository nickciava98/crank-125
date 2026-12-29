"""Row 6, Theorem G at level t (first level) for large t: the core side, reduced.
s = a.c + b.m, c = charges of the t-core, m = sizes of the t-quotient components.
V(a, b) = sum_j T_a[j] W_b[j],  T_a[j] = sum_{cores of size n - t j} w^(a.c),  W_b[j] = [y^j] prod_i P(w^(b_i) y).
Reductions (all exact):
  (i)  a ~ a + u*1 (sum c = 0) and a ~ a + u*iota, iota = (0, 1, ..., t-1): iota.c = |core| = n (mod t) on every core
       in play, so T_{a + u iota} = w^(u n) T_a.  Normal form a_0 = a_1 = 0, free coordinates a_2..a_{t-1}.
  (ii) Galois: V(ka, kb) = sigma_k V(a, b); keep the a whose first nonzero coordinate is 1 (and a = 0).
  (iii) projective: if T_a = mu T_a' in F_P1 and in F_P2, then V(a, b) = mu V(a', b) in both primes, so a nonzero
       value for a' in F_P1 proves V(a, b) != 0.  One representative per projective class (exact rows, no hashing).
T_a is computed by a DFT over the free coordinates, sliced on the last S coordinates.
Output: reps_<t>_<n>.npz with  A (reps, a_2..a_{t-1}), T1, T2 (normalized rows), MULT (class sizes), ZEROT (a with
T_a = 0 in both primes: V = 0 for every b; none expected).
Usage: gt1.py t n S nproc"""
import sys, os, time, itertools
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
t, n, S, NPROC = (int(x) for x in sys.argv[1:5])
J = n // t
D = t - 2
F = D - S


def isprime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def primes(k):
    out, P = [], (2 ** 21) // t * t + 1
    while len(out) < k:
        if isprime(P): out.append(P)
        P -= t
    return out


PR = primes(2)
GS = [next(pow(h, (P - 1) // t, P) for h in range(2, 1000) if pow(h, (P - 1) // t, P) != 1) for P in PR]
R = np.fromfile(os.path.join(HERE, f"cores_{t}_{n}.bin"), dtype=np.int16).reshape(-1, t + 1).astype(np.int64)
JJ = R[:, 0]
C = R[:, 3:] % t                                  # c_2..c_{t-1} mod t
CF, CS = C[:, :F], C[:, F:]
IDX = np.zeros(len(R), dtype=np.int64)
for k in range(F): IDX = IDX * t + CF[:, k]       # first free coordinate most significant (C order)
FLAT = JJ * t ** F + IDX


def inv_table(P):
    return None


def dft_slice(sl, P, g):
    pw = np.array([pow(g, e, P) for e in range(t)], dtype=np.int64)
    e = (CS * np.array(sl, dtype=np.int64)).sum(1) % t if S else np.zeros(len(R), dtype=np.int64)
    A = np.bincount(FLAT, weights=pw[e].astype(np.float64), minlength=(J + 1) * t ** F)
    A = np.fmod(A, P).reshape((J + 1,) + (t,) * F)
    Wm = np.array([[pow(g, (x * y) % t, P) for y in range(t)] for x in range(t)], dtype=np.float64)
    for ax in range(1, F + 1):
        A = np.fmod(np.moveaxis(np.tensordot(A, Wm, axes=([ax], [1])), -1, ax), P)
    return A.reshape(J + 1, t ** F).T.astype(np.int64)      # row = free index of a, col = j


AF = np.array(list(itertools.product(range(t), repeat=F)), dtype=np.int64)   # same C order as IDX


def galois_mask(sl):
    a = np.concatenate([AF, np.tile(np.array(sl, dtype=np.int64), (len(AF), 1))], axis=1) if S else AF
    nz = a != 0
    first = np.where(nz.any(1), a[np.arange(len(a)), nz.argmax(1)], 1)
    return a, first == 1


def normalize(T, P):
    nz = T != 0
    has = nz.any(1)
    lead = np.where(has, T[np.arange(len(T)), nz.argmax(1)], 1)
    inv = np.array([pow(int(x), P - 2, P) for x in lead], dtype=np.int64) if len(lead) < 50000 else \
        np.vectorize(lambda x: pow(int(x), P - 2, P), otypes=[np.int64])(lead)
    return (T * inv[:, None]) % P, has


def uniq_rows(K):
    """unique rows of an int64 matrix K (exact), with first index and counts"""
    Kc = np.ascontiguousarray(K.astype(np.uint32))
    v = Kc.view(np.dtype((np.void, Kc.dtype.itemsize * Kc.shape[1]))).ravel()
    _, first, cnt = np.unique(v, return_index=True, return_counts=True)
    return first, cnt


def work(sl):
    a, mask = galois_mask(sl)
    out = []
    for P, g in zip(PR, GS):
        T = dft_slice(sl, P, g)[mask]
        Tn, has = normalize(T, P)
        out.append((Tn, has))
    a = a[mask]
    zeroT = ~(out[0][1] | out[1][1])
    K = np.concatenate([out[0][0], out[1][0]], axis=1)
    first, cnt = uniq_rows(K)
    return a[first], K[first], cnt, a[zeroT]


if __name__ == "__main__":
    t0 = time.time()
    slices = list(itertools.product(range(t), repeat=S))
    print(f"t={t} n={n} J={J} cores={len(R)} P={PR} g={GS} free={F} slices={len(slices)}", flush=True)
    A_all, K_all, M_all, Z_all = [], [], [], []
    done = 0
    with Pool(NPROC) as pool:
        for a, K, cnt, z in pool.imap_unordered(work, slices):
            A_all.append(a); K_all.append(K); M_all.append(cnt); Z_all.append(z)
            done += 1
            if done % 50 == 0 or done == len(slices):
                Ac, Kc, Mc = np.concatenate(A_all), np.concatenate(K_all), np.concatenate(M_all)
                first, _ = uniq_rows(Kc)
                # merge multiplicities exactly
                Kc32 = np.ascontiguousarray(Kc.astype(np.uint32))
                v = Kc32.view(np.dtype((np.void, Kc32.dtype.itemsize * Kc32.shape[1]))).ravel()
                u, first, inv = np.unique(v, return_index=True, return_inverse=True)
                Mm = np.bincount(inv.ravel(), weights=Mc, minlength=len(u)).astype(np.int64)
                A_all, K_all, M_all = [Ac[first]], [Kc[first]], [Mm]
                print(f"  {done}/{len(slices)} slices, classes {len(first)}, a's {Mm.sum()}  [{time.time() - t0:.0f}s]",
                      flush=True)
    A, K, M = A_all[0], K_all[0], M_all[0]
    Z = np.concatenate(Z_all) if Z_all else np.zeros((0, D), dtype=np.int64)
    np.savez(os.path.join(HERE, f"reps_{t}_{n}.npz"), A=A, T1=K[:, :J + 1], T2=K[:, J + 1:], MULT=M, ZEROT=Z,
             PR=np.array(PR), GS=np.array(GS))
    print(f"done: {len(A)} projective classes covering {M.sum()} Galois-normal a's; T_a = 0: {len(Z)}  "
          f"[{time.time() - t0:.0f}s]", flush=True)
