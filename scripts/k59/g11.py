"""Row 6: Theorem G for t^2 at the first level t, streamed by slices (t = 11, n = 116; controls t = 5, 7).
Same reductions as gt1.py (a_0 = a_1 = 0 by the phases 1 and iota; Galois-normal a, first nonzero coordinate 1), no
projective classes.  Per slice: T_a in two small primes q1, q2 < 2^14 (DFT over the free coordinates), every
multiset b tested by the C kernel pk.c (zero mod q1 and q2), then each hit re-tested in two large primes P1, P2 with T_a
recomputed directly from the cores.  A nonzero value in any prime proves V(a, b) != 0.
Conjugation (iv): c -> c', c'_i = -c_{t-1-i}, preserves the size of the core, so T_a = T_{-rev a}; after the phase and
Galois normal forms this is an involution a -> a* on the Galois-normal a, with Z(a*) = k Z(a) for a unit k.  Only a with
code(a) <= code(a*) are tested; weight 2 if a* != a, 1 if a* = a.  Kept: hits zero in all four
primes (superset of the true zeros).  a with T_a = 0 mod q1 and q2 ("universal") are handled apart: every b is tested
in the large primes.
Per-slice results in out<t>_<n>/s_<slice>.npz (resumable).   Usage: g11.py t n S nproc"""
import sys, os, time, itertools, ctypes
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
t, n, S, NPROC = (int(x) for x in sys.argv[1:5])
J = n // t
K = J + 1
D = t - 2
F = D - S
OUT = os.path.join(HERE, f"out{t}_{n}")
os.makedirs(OUT, exist_ok=True)


def isprime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def primes_below(top, k):
    out, P = [], top // t * t + 1
    while len(out) < k:
        if P < top and isprime(P): out.append(P)
        P -= t
    return out


def root(P):
    return next(pow(h, (P - 1) // t, P) for h in range(2, 1000) if pow(h, (P - 1) // t, P) != 1)


QS = primes_below(2 ** 14, 2)
PS = primes_below(2 ** 21, 2)
assert K * (QS[0] - 1) ** 2 < 2 ** 32
GQ = [root(q) for q in QS]
GP = [root(P) for P in PS]

R = np.fromfile(os.path.join(HERE, f"cores_{t}_{n}.bin"), dtype=np.int16).reshape(-1, t + 1).astype(np.int64)
JJ = R[:, 0]
CALL = R[:, 3:] % t                                # c_2..c_{t-1} mod t
CF, CS = CALL[:, :F], CALL[:, F:]
IDX = np.zeros(len(R), dtype=np.int64)
for k in range(F): IDX = IDX * t + CF[:, k]
FLAT = JJ * t ** F + IDX
AF = np.array(list(itertools.product(range(t), repeat=F)), dtype=np.int64)
B = list(itertools.combinations_with_replacement(range(t), t))
NB = len(B)

pm = [1] + [0] * J
for k in range(1, J + 1):
    for i in range(k, J + 1): pm[i] += pm[i - k]


def wtable(P, g):
    f = [np.array([pm[m] * pow(g, (x * m) % t, P) % P for m in range(K)], dtype=np.int64) for x in range(t)]
    W = np.zeros((NB, K), dtype=np.int64)
    pref = {(): np.eye(1, K, dtype=np.int64)[0]}
    for i, b in enumerate(B):
        k = len(b)
        while b[:k] not in pref: k -= 1
        acc = pref[b[:k]]
        for q in range(k, t):
            acc = np.convolve(acc, f[b[q]])[:K] % P
            pref[b[:q + 1]] = acc
        W[i] = acc
    return W


WQ = [np.ascontiguousarray(wtable(q, g).T.astype(np.uint32)) for q, g in zip(QS, GQ)]
WP = [wtable(P, g) for P, g in zip(PS, GP)]
LIB = ctypes.CDLL(os.path.join(HERE, "pk3.so" if K == 11 else "pk.so"))
LIB.pairtest.restype = ctypes.c_long
LIB.pairtest.argtypes = [ctypes.c_int, ctypes.c_long, ctypes.c_long] + [ctypes.c_void_p] * 4 + \
    [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_long]


def dft_slice(sl, P, g):
    pw = np.array([pow(g, e, P) for e in range(t)], dtype=np.float64)
    e = (CS * np.array(sl, dtype=np.int64)).sum(1) % t if S else np.zeros(len(R), dtype=np.int64)
    A = np.bincount(FLAT, weights=pw[e], minlength=K * t ** F)
    A = np.fmod(A, P).reshape((K,) + (t,) * F)
    Wm = np.array([[pow(g, (x * y) % t, P) for y in range(t)] for x in range(t)], dtype=np.float64)
    for ax in range(1, F + 1):
        A = np.fmod(np.moveaxis(np.tensordot(A, Wm, axes=([ax], [1])), -1, ax), P)
    return A.reshape(K, t ** F).T.astype(np.int64)


def direct_T(a, P, g):
    """T_a[j] mod P from the cores, a = (a_2..a_{t-1})"""
    e = (CALL @ np.asarray(a, dtype=np.int64)) % t
    pw = np.array([pow(g, int(x), P) for x in range(t)], dtype=np.int64)
    return np.bincount(JJ, weights=pw[e].astype(np.float64), minlength=K).astype(np.int64) % P


def code(x):
    out = np.zeros(len(x), dtype=np.int64)
    for k in range(x.shape[1]): out = out * t + x[:, k]
    return out


def conj_weight(a):
    """a: Galois-normal (a_2..a_{t-1}); 0 if a* < a (skip), 1 if a* = a, 2 if a* > a"""
    full = np.concatenate([np.zeros((len(a), 2), dtype=np.int64), a], axis=1)
    r = (-full[:, ::-1]) % t
    r = (r - r[:, :1] - (r[:, 1:2] - r[:, :1]) * np.arange(t)) % t
    x = r[:, 2:]
    nz = x != 0
    lead = np.where(nz.any(1), x[np.arange(len(x)), nz.argmax(1)], 1)
    inv = np.array([pow(int(v), -1, t) for v in range(1, t)], dtype=np.int64)[lead - 1]
    x = (x * inv[:, None]) % t
    ca, cx = code(a), code(x)
    return np.where(cx < ca, 0, np.where(cx == ca, 1, 2))


def work(sl):
    fn = os.path.join(OUT, "s_" + "_".join(map(str, sl)) + ".npz")
    if os.path.exists(fn): return fn, None
    t0 = time.time()
    a = np.concatenate([AF, np.tile(np.array(sl, dtype=np.int64), (len(AF), 1))], axis=1) if S else AF
    nz = a != 0
    first = np.where(nz.any(1), a[np.arange(len(a)), nz.argmax(1)], 1)
    mask = first == 1
    a = a[mask]
    ws = conj_weight(a)
    mask[np.nonzero(mask)[0][ws == 0]] = False
    a, ws = a[ws > 0], ws[ws > 0]
    TQ = [dft_slice(sl, q, g)[mask] for q, g in zip(QS, GQ)]
    univ = ~(TQ[0].any(1) | TQ[1].any(1))
    keep = np.nonzero(~univ)[0]
    T1 = np.ascontiguousarray(TQ[0][keep].astype(np.uint32))
    T2 = np.ascontiguousarray(TQ[1][keep].astype(np.uint32))
    cap = 50_000_000
    buf = np.zeros(2 * cap, dtype=np.int64)
    nh = LIB.pairtest(K, len(keep), NB, T1.ctypes.data, T2.ctypes.data, WQ[0].ctypes.data, WQ[1].ctypes.data,
                      QS[0], QS[1], buf.ctypes.data, cap)
    assert nh >= 0, "hit buffer overflow"
    hits = buf[:2 * nh].reshape(-1, 2)
    hits[:, 0] = keep[hits[:, 0]]
    ia_list = sorted(set(hits[:, 0].tolist()) | set(np.nonzero(univ)[0].tolist()))
    za, zb = [], []
    for ia in ia_list:
        bs = np.arange(NB) if univ[ia] else hits[hits[:, 0] == ia, 1]
        ok = np.ones(len(bs), dtype=bool)
        for P, g, W in zip(PS, GP, WP):
            T = direct_T(a[ia], P, g)
            ok &= (W[bs] @ T) % P == 0
        za += [ia] * int(ok.sum()); zb += bs[ok].tolist()
    za = np.array(za, dtype=np.int64)
    np.savez(fn, A=a[za] if len(za) else np.zeros((0, D), dtype=np.int64), B=np.array(zb, dtype=np.int64),
             WT=ws[za] if len(za) else np.zeros(0, dtype=np.int64), NA=len(a), NAW=int(ws.sum()),
             NUNIV=int(univ.sum()), NHITS=nh, UNIVA=a[univ])
    return fn, (len(a), int(univ.sum()), nh, len(zb), time.time() - t0)


if __name__ == "__main__":
    t0 = time.time()
    slices = list(itertools.product(range(t), repeat=S))
    print(f"t={t} n={n} K={K} cores={len(R)} q={QS} P={PS} free={F} slices={len(slices)} multisets={NB}", flush=True)
    done = 0
    with Pool(NPROC) as pool:
        for fn, info in pool.imap_unordered(work, slices):
            done += 1
            if info:
                print(f"  {os.path.basename(fn)}: a's {info[0]}, universal {info[1]}, kernel hits {info[2]}, "
                      f"zeros in 4 primes {info[3]}  [{info[4]:.0f}s] ({done}/{len(slices)}, {time.time() - t0:.0f}s)",
                      flush=True)
    print("done", flush=True)
