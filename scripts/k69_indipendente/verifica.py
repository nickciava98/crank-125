import itertools
import math
import sys

import numpy as np


def partition_counts(n):
    p = [1] + [0] * n
    for part in range(1, n + 1):
        for s in range(part, n + 1):
            p[s] += p[s - part]
    return p


def core_gf(t, nmax):
    # prod_k (1-q^{tk})^t / (1-q^k)
    a = [1] + [0] * nmax
    for k in range(1, nmax + 1):
        for s in range(k, nmax + 1):
            a[s] += a[s - k]
    for k in range(1, nmax // t + 1):
        for _ in range(t):
            for s in range(nmax, t * k - 1, -1):
                a[s] -= a[s - t * k]
    return a


def enumerate_cores(t, nmax):
    # charges c with sum 0, size = (t/2) sum c^2 + sum i c_i
    b = np.arange(t) - (t - 1) / 2
    bn = math.sqrt(float((b * b).sum()))
    rmax = (bn + math.sqrt(bn * bn + 2 * t * nmax)) / t
    cm = int(math.floor(rmax)) + 1
    rng = np.arange(-cm, cm + 1)
    grids = np.meshgrid(*([rng] * (t - 1)), indexing="ij")
    cs = [g.ravel().astype(np.int64) for g in grids]
    cs.append(-sum(cs))
    c = np.stack(cs, axis=1)
    sq = (c * c).sum(axis=1)
    lin = (c * np.arange(t)).sum(axis=1)
    size2 = t * sq + 2 * lin
    assert np.all(size2 % 2 == 0)
    size = size2 // 2
    keep = (size >= 0) & (size <= nmax)
    assert np.all(size >= 0)
    return c[keep], size[keep]


def necklace_counts(t, kmax):
    # M[k][q]: m in N^t, sum=k, min=0, sum i m_i = 0 mod t, Q = sum i^2 m_i mod t
    # dp[k, s1, s2, z]
    dp = np.zeros((kmax + 1, t, t, 2), dtype=object)
    dp[0, 0, 0, 0] = 1
    for i in range(t):
        new = np.zeros_like(dp)
        for k in range(kmax + 1):
            for s1 in range(t):
                for s2 in range(t):
                    for z in range(2):
                        v = dp[k, s1, s2, z]
                        if v == 0:
                            continue
                        for mi in range(0, kmax - k + 1):
                            nz = 1 if (z or mi == 0) else 0
                            new[k + mi, (s1 + i * mi) % t, (s2 + i * i * mi) % t, nz] += v
        dp = new
    M = np.zeros((kmax + 1, t), dtype=object)
    for k in range(kmax + 1):
        for q in range(t):
            M[k, q] = dp[k, 0, q, 1]
    return M


def necklace_brute(t, k):
    out = [0] * t
    for m in itertools.product(range(k + 1), repeat=t):
        if sum(m) != k or min(m) != 0:
            continue
        if sum(i * mi for i, mi in enumerate(m)) % t:
            continue
        out[sum(i * i * mi for i, mi in enumerate(m)) % t] += 1
    return out


def joint_array(t, N, cores, sizes):
    P = partition_counts(N)
    M = necklace_counts(t, N)
    W = np.zeros((N + 1, t), dtype=object)
    for r in range(N + 1):
        for nu in range(1, r + 1):
            if nu % t == 0:
                continue
            for k in range(1, r // nu + 1):
                if k % t == 0:
                    continue
                rest = r - nu * k
                if rest % t:
                    continue
                for q in range(t):
                    W[r, q] += M[k, q] * P[rest // t]
    assert W.max() < 2 ** 62
    W = W.astype(np.int64)
    F = np.zeros((t,) * t, dtype=np.int64)
    flat = F.reshape(-1)
    cmod = cores[:, : t - 1] % t
    idx = np.ravel_multi_index(tuple(cmod.T), (t,) * (t - 1)) * t
    for q in range(t):
        w = W[N - sizes, q]
        np.add.at(flat, idx + q, w)
    return F, W


def group_ring_transform(F, t):
    G = np.zeros(F.shape + (t,), dtype=np.int64)
    G[..., 0] = F
    for d in range(t):
        Gd = np.moveaxis(G, d, 0)
        out = np.zeros_like(Gd)
        for a in range(t):
            acc = np.zeros_like(Gd[0])
            for x in range(t):
                acc += np.roll(Gd[x], (a * x) % t, axis=-1)
            out[a] = acc
        G = np.moveaxis(out, 0, d)
    return G


def analyse(t, N, log, primes):
    cores, sizes = enumerate_cores(t, N)
    F, W = joint_array(t, N, cores, sizes)
    total = int(F.sum())
    H = group_ring_transform(F, t)
    Hf = H.reshape(-1, t)
    assert np.array_equal(Hf[0], np.array([total] + [0] * (t - 1)))
    assert np.all(Hf.sum(axis=1) == total)
    const = np.all(Hf == Hf[:, :1], axis=1)
    const[0] = False
    n_equi = int(const.sum())
    log(f"t={t} N={N}: |R1| = {total}, |R1| mod {t} = {total % t}, nuclei <= N: {len(cores)}")
    log(f"  forme equidistribuite: {n_equi} su {t ** t - 1}")
    log(f"  somme di caratteri nulle in Z[zeta_{t}] (= istogramma costante): {n_equi} forme"
        f" -> {n_equi} su {t ** t - 1} somme S(a,j)")
    allzero = np.ones(Hf.shape[0] - 1, dtype=bool)
    for p in primes:
        g = next(g for g in range(2, p) if pow(g, (p - 1) // t, p) != 1)
        w = pow(g, (p - 1) // t, p)
        pw = np.array([pow(w, v, p) for v in range(t)], dtype=np.int64)
        S = ((Hf % p) * pw % p).sum(axis=1) % p
        zp = int((S[1:] == 0).sum())
        log(f"  controllo mod p={p} (omega={w}): somme nulle mod p = {zp}"
            f" (>= esatte {n_equi}: {zp >= n_equi}); nonnulle mod p => nonnulle in Z[zeta]")
        assert np.all(S[1:][const[1:]] == 0)
        allzero &= S[1:] == 0
    log(f"  forme con somma nulla modulo TUTTI i primi {primes}: {int(allzero.sum())}")
    nj0 = sum(1 for i in np.nonzero(const)[0] if i % t == 0)
    log(f"  di cui equidistribuite con j=0: {nj0}")
    # direct sample check of H against F
    rng = np.random.default_rng(1)
    xs = np.array(np.unravel_index(np.arange(F.size), F.shape)).T
    fv = F.reshape(-1)
    for _ in range(20):
        aj = rng.integers(0, t, size=t)
        L = (xs @ aj) % t
        hist = np.bincount(L, weights=None, minlength=t) * 0
        hist = np.array([int(fv[L == v].sum()) for v in range(t)])
        flat_idx = np.ravel_multi_index(tuple(aj), (t,) * t)
        assert np.array_equal(hist, Hf[flat_idx])
    log("  controllo a campione (20 forme casuali, istogramma diretto da F) = OK")
    return total, const, Hf, F


def main():
    out = []

    def log(s):
        print(s)
        sys.stdout.flush()
        out.append(s)

    log("== Controlli preliminari ==")
    for t in (5, 7):
        cores, sizes = enumerate_cores(t, 40)
        cnt = np.bincount(sizes, minlength=41)[:41]
        gf = core_gf(t, 40)
        ok = list(cnt) == gf
        log(f"t={t}: #t-nuclei per taglia 0..40 con |k|=(t/2)sum c^2 + sum i c_i coincide"
            f" con prod(1-q^tk)^t/(1-q^k): {ok}")
        assert ok
    for t, kmax in ((5, 9), (7, 8)):
        M = necklace_counts(t, kmax)
        ok = all(list(M[k]) == necklace_brute(t, k) for k in range(1, kmax + 1))
        log(f"t={t}: conteggio collane DP == forza bruta per k<=={kmax}: {ok}")
        assert ok

    log("")
    log("== Punto 1: t=7, N=131 ==")
    total7, const7, _, _ = analyse(7, 131, log, [29, 43, 71, 113])

    log("")
    log("== Punto 2: t=5, N=14,19,24 ==")
    t = 5
    special = set()
    for alpha in range(1, 5):
        for j in range(1, 5):
            a = tuple((alpha * (i * i - 16)) % 5 for i in range(4))
            special.add(a + (j,))
    res5 = {}
    for N in (14, 19, 24):
        total, const, Hf, F = analyse(5, N, log, [11, 31])
        sp_idx = [np.ravel_multi_index(s, (5,) * 5) for s in special]
        n_sp = int(sum(const[i] for i in sp_idx))
        log(f"  delle 16 forme alpha*(i^2-16), j in 1..4: equidistribuite {n_sp}/16 (distinte: {len(special)})")
        equi = [tuple(int(v) for v in np.unravel_index(i, (5,) * 5)) for i in np.nonzero(const)[0]]
        extra = sorted(set(equi) - special)
        log(f"  forme equidistribuite fuori dalle 16: {len(extra)}" + (f" es. {extra[:8]}" if extra else ""))
        res5[N] = (total, F)

    log("")
    log("== Punto 3: enumerazione diretta t=5, N=14 ==")
    N = 14
    parts_by_n = {n: list(gen_partitions(n)) for n in range(N + 1)}
    cores = []
    formula_ok = True
    for n in range(N + 1):
        for lam in parts_by_n[n]:
            if not is_core(lam, t):
                continue
            c = charges(lam, t)
            s = (t * sum(x * x for x in c) + 2 * sum(i * x for i, x in enumerate(c))) // 2
            if s != n:
                formula_ok = False
            cores.append((lam, c))
    log(f"  5-nuclei di taglia <= 14 (partizioni con nessun uncino divisibile per 5): {len(cores)}")
    log(f"  cariche dall'abaco (beta-set, B multiplo di 5): taglia = (5/2)sum c^2 + sum i c_i per tutti: {formula_ok}")
    elements = []
    for lam, c in cores:
        n1 = sum(lam)
        for nu in range(1, N + 1):
            if nu % t == 0:
                continue
            for k in range(1, (N - n1) // nu + 1):
                if k % t == 0:
                    continue
                rest = N - n1 - nu * k
                if rest % t:
                    continue
                for m in itertools.product(range(k + 1), repeat=t):
                    if sum(m) != k or min(m) != 0 or sum(i * x for i, x in enumerate(m)) % t:
                        continue
                    for pi in parts_by_n[rest // t]:
                        elements.append((lam, tuple(c), nu, m, pi))
    log(f"  elementi enumerati esplicitamente: {len(elements)}")
    Fd = np.zeros((5,) * 5, dtype=np.int64)
    for lam, c, nu, m, pi in elements:
        q = sum(i * i * x for i, x in enumerate(m)) % t
        Fd[tuple(x % t for x in c[:4]) + (q,)] += 1
    total14, F14 = res5[14]
    log(f"  confronto con il metodo per conteggi: totale {total14}, legge congiunta identica: {np.array_equal(Fd, F14)}")
    log(f"  (le cariche dei nuclei enumerati da partizioni coincidono come multinsieme con quelle generate:"
        f" {sorted(c for _, c in cores) == sorted(map(tuple, enumerate_cores(5, 14)[0].tolist()))})")

    with open(sys.argv[1], "w") as fh:
        fh.write("\n".join(out) + "\n")


def gen_partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in gen_partitions(n - p, p):
            yield (p,) + rest


def is_core(lam, t):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, li in enumerate(lam):
        for j in range(li):
            h = li - j + conj[j] - i - 1
            if h % t == 0:
                return False
    return True


def charges(lam, t):
    B = t * (len(lam) // t + 2)
    lam = list(lam) + [0] * (B - len(lam))
    beta = [lam[j] - (j + 1) + B for j in range(B)]
    cnt = [0] * t
    for b in beta:
        cnt[b % t] += 1
    return tuple(x - B // t for x in cnt)


if __name__ == "__main__":
    main()
