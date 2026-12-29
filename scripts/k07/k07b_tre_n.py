# Row 5 at the minimum size of the mandate: Pi(3,5), prod (1 - z^j q^k)^(-e_j), |j| <= 3, |e_j| <= 5, sum e_j = 1.
# One exp-recurrence gives [q^n] for every n <= 124, so n = 74, 99, 124 are screened together, in chunks.
# Level 5 (g^25), then level 25 (g^5) on the survivors; a nonzero value mod P is a proof (Eval.lean).
import sys, itertools, numpy as np, time
from k07_prodotti import primes, root, mulmod, logseries, exact_coeffs
NS = (74, 99, 124)
def series_batch(E, js, d, N, P, g):
    L = np.stack([logseries(pow(g, (j*d) % 125, P), N, P) for j in js])
    Ls = np.zeros((E.shape[0], N+1), dtype=np.int64)
    for c in range(len(js)):
        Ls = (Ls + (E[:, c:c+1] % P) * L[c][None, :]) % P
    kg = (np.arange(N+1)[None, :] * Ls) % P
    f = np.zeros_like(Ls); f[:, 0] = 1
    for n in range(1, N+1):
        s = np.zeros(E.shape[0], dtype=np.int64)
        for k in range(1, n+1):
            s = (s + mulmod(kg[:, k], f[:, n-k], P)) % P
        f[:, n] = mulmod(s, np.full_like(s, pow(n, P-2, P)), P)
    return f
if __name__ == "__main__":
    J = int(sys.argv[1]); Emax = int(sys.argv[2]); part = int(sys.argv[3]); parts = int(sys.argv[4])
    js = list(range(-J, J+1)); t0 = time.time()
    Es = np.array([e for e in itertools.product(range(-Emax, Emax+1), repeat=len(js)) if sum(e) == 1], dtype=np.int64)
    print(f"J={J} |e|<={Emax}: {len(Es)} products; part {part}/{parts}", flush=True)
    Es = Es[part::parts]
    import os; P = primes(2)[int(os.environ.get("K07_PRIME", "0"))]; g = root(P); print("P =", P, "g =", g, flush=True)
    surv = {n: {5: 0, 25: []} for n in NS}
    CH = 50000
    for c0 in range(0, len(Es), CH):
        E = Es[c0:c0+CH]
        f5 = series_batch(E, js, 25, 124, P, g)
        idx = {n: np.nonzero(f5[:, n] == 0)[0] for n in NS}
        allidx = np.unique(np.concatenate([idx[n] for n in NS]))
        if len(allidx):
            f25 = series_batch(E[allidx], js, 5, 124, P, g)
            pos = {i: k for k, i in enumerate(allidx)}
            for n in NS:
                surv[n][5] += len(idx[n])
                for i in idx[n]:
                    if f25[pos[i], n] == 0: surv[n][25].append(tuple(int(x) for x in E[i]))
        print(f"  chunk {c0//CH}: done {min(c0+CH, len(Es))}/{len(Es)}  " +
              "  ".join(f"n={n}: mod5 {surv[n][5]} mod25 {len(surv[n][25])}" for n in NS) + f"  [{time.time()-t0:.0f}s]", flush=True)
    for n in NS:
        print(f"n={n}: survivors at level 5 {surv[n][5]}, at level 25 {len(surv[n][25])}", surv[n][25][:20])
