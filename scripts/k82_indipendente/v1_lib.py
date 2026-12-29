def _nuclei_counts(M):
    import numpy as np
    KMAX = 5 * M + 4
    R = int(np.ceil(np.sqrt(2 * KMAX / 5.0))) + 6
    rg = np.arange(-R, R + 1)
    C = np.array(np.meshgrid(rg, rg, rg, rg, indexing="ij")).reshape(4, -1).T
    c0 = -C.sum(axis=1)
    k = (5 * (c0 * c0 + (C * C).sum(axis=1))) // 2 + C @ np.array([1, 2, 3, 4])
    Q = C @ np.array([1, 4, 9, 16])
    s = k <= KMAX
    assert np.abs(C[s]).max() < R - 1 and np.abs(c0[s]).max() < R - 1
    out = np.zeros((5, 5, M + 1), dtype=np.int64)
    np.add.at(out, (k[s] % 5, Q[s] % 5, k[s] // 5), 1)
    return out


_cache = {}


def serie_N(r, ja, jb, M):
    if M not in _cache:
        _cache[M] = _nuclei_counts(M)
    v0 = (4 * r) % 5
    return _cache[M][r, (v0 + ja) % 5] - _cache[M][r, (v0 + jb) % 5]


def serie_P(r, kind, M):
    a = [0] * (M + 1)
    a[0] = 1

    def mul(n, e):
        for _ in range(e):
            for i in range(M, n - 1, -1):
                a[i] -= a[i - n]

    for n in range(1, M + 1):
        if n % 5 == 0:
            mul(n, 3)
        if n % 25 == 0:
            mul(n, 1)
        if n % 5 in (1, 4):
            mul(n, r)
        if n % 5 in (2, 3):
            mul(n, 3 - r)
        if n % 5 == 0 and (n // 5) % 5 in (2, 3) and kind == "H":
            mul(n, 1)
        if n % 5 == 0 and (n // 5) % 5 in (1, 4) and kind == "G":
            mul(n, 1)
    if kind == "G":
        a = [0] + a[:-1]
    return a
