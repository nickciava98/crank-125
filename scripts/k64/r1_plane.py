"""k64 (giro 61, riga 6): una quarta coordinata su R1' al livello 625?
Stessa famiglia R1-lin di k62/r1_lin.py (13 coordinate: c1..c4 di κ', (n, k, m1, m2, m3) della collana, d1..d4 di ρ0),
ma con la torre completa (ρ1, ρ2, ... contati) e le collane per programmazione dinamica sui residui (k fino a N).
Per ogni N = 5K + 4 calcola S(L) = Σ_{R1'(K)} ω^{L} per tutte le 5^13 forme e salva Z(N) = {L ≠ 0 : S = 0} come bitset.
Uscita: zeri_<N>.npy (bitset); controllo: N = 14 deve dare 4 600 zeri (k62/hits_14.txt)."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto

def necklace_hist(N):
    """H0[k, r1, r2, r3] = #{m ∈ N^5 : min m = 0, Σm = k, Σ i m_i ≡ 0, m_i ≡ r_i (i = 1, 2, 3)} per k ≤ N."""
    G = np.zeros((N + 1, 5, 5, 5, 5), dtype=object)       # (k, r1, r2, r3, s = Σ i m_i mod 5)
    G[:, 0, 0, 0, 0] = 1                                  # coordinata 0: m0 = k qualunque
    for i in (1, 2, 3, 4):
        new = np.zeros_like(G)
        for x in range(N + 1):                            # m_i = x
            sh = [0, 0, 0, (i * x) % 5]
            if i <= 3: sh[i - 1] = x % 5
            src = G[:N + 1 - x]
            src = np.roll(src, shift=sh, axis=(1, 2, 3, 4))
            new[x:] += src
        G = new
    H0 = G.copy()
    H0[5:] -= np.roll(G[:-5], shift=(1, 1, 1), axis=(1, 2, 3))
    return H0[:, :, :, :, 0]

def build(N):
    w = np.exp(2j * np.pi / 5)
    cores = cores_upto(5, N)
    coef4 = np.array(list(itertools.product(range(5), repeat=4)))
    A = np.zeros((625, N + 1), complex)
    for s, c in cores: A[:, s] += w ** (coef4 @ np.array(c[1:]) % 5)
    S3 = N // 5
    T = np.zeros((625, S3 + 1), complex)
    for s, c in cores:
        if s <= S3: T[:, s] += w ** (coef4 @ np.array(c[1:]) % 5)
    # torre: ρ1, ρ2, ... con peso 25^j |ρ_j| nella variabile s3 (|π| = |ρ0| + 25|ρ1| + ...)
    cc = np.zeros(S3 + 1)
    for s, c in cores:
        if s <= S3: cc[s] += 1
    tower = np.zeros(S3 + 1); tower[0] = 1; sc = 25
    while sc <= S3:
        f = np.zeros(S3 + 1); f[::sc] = cc[:S3 // sc + 1]
        tower = np.convolve(tower, f)[:S3 + 1]; sc *= 25
    T = np.array([np.convolve(row, tower)[:S3 + 1] for row in T])
    H0 = necklace_hist(N)
    for k in range(1, N + 1):
        if k % 5: assert H0[k].sum() == (k ** 3 + 5 * k) // 6, k
    coef5 = np.array(list(itertools.product(range(5), repeat=5)))
    B = np.zeros((3125, N + 1), complex)
    for n in range(1, N + 1):
        for k in range(1, N // n + 1):
            if (n * k) % 5 == 0: continue
            h = H0[k].astype(np.int64)
            for r in zip(*np.nonzero(h)):
                f = np.array([n % 5, k % 5, r[0], r[1], r[2]])
                B[:, n * k] += h[r] * w ** (coef5 @ f % 5)
    return A, B, T

def zeros(N, tol=1e-7):
    A, B, T = build(N)
    Z = np.zeros(5 ** 13, dtype=bool)
    tot = None
    for ai in range(625):
        M = np.zeros((625, N + 1), complex)
        nz = np.nonzero(np.abs(A[ai]) > 0)[0]
        for s3 in range(N // 5 + 1):
            for s1 in nz:
                t = N - 5 * s3 - s1
                if t < 0: break
                M[:, t] += A[ai, s1] * T[:, s3]
        S = M @ B.T                                       # (e, b)
        if ai == 0: tot = S[0, 0].real
        zz = np.abs(S) < tol * max(1.0, abs(tot))
        # indice globale della forma: ai*5^9 + bi*5^4 + ei  (ordine di k62: (ai, bi, ei))
        idx = ai * 5 ** 9 + np.arange(3125)[None, :] * 625 + np.arange(625)[:, None]
        Z[idx[zz]] = True
    Z[0] = False
    return tot, Z

if __name__ == '__main__':
    for N in map(int, sys.argv[1:]):
        tot, Z = zeros(N)
        np.save(f'zeri_{N}.npy', np.packbits(Z))
        print(f"N = {N} (n = {5 * N + 4}): |R1'| = {tot:.0f}, zeri = {int(Z.sum())}", flush=True)

PRIMES = [(1048571, 225926), (1048391, 51196)]

def build_exact(N):
    """Istogrammi esatti per residui: A[s][a-res], T, B come dizionari di conteggi interi (per il controllo esatto)."""
    cores = cores_upto(5, N)
    return cores, necklace_hist(N)

def zeros_p(N, p, g, t0=None, r0=None, excl4=False):
    cores = cores_upto(5, N)
    gp = np.array([pow(g, e, p) for e in range(5)], dtype=np.int64)
    coef4 = np.array(list(itertools.product(range(5), repeat=4)))
    A = np.zeros((625, N + 1), np.int64)
    S3 = N // 5
    T = np.zeros((625, S3 + 1), np.int64)
    cc = np.zeros(S3 + 1, np.int64)
    for s, c in cores:
        v = gp[coef4 @ np.array(c[1:]) % 5]
        A[:, s] = (A[:, s] + v) % p
        if s <= S3:
            if excl4 and s % 5 == 4: continue
            if r0 is None or s % 5 == r0: T[:, s] = (T[:, s] + v) % p
            cc[s] += 1
    tower = [1] + [0] * S3; sc = 25
    while sc <= S3:
        new = [0] * (S3 + 1)
        for i, x in enumerate(tower):
            if x:
                for j in range(0, S3 + 1 - i, sc):
                    new[i + j] += x * int(cc[j // sc])
        tower = new; sc *= 25
    T2 = np.zeros_like(T)
    for i, x in enumerate(tower):
        if x: T2[:, i:] = (T2[:, i:] + (x % p) * T[:, :S3 + 1 - i]) % p
    T = T2
    H0 = necklace_hist(N)
    coef5 = np.array(list(itertools.product(range(5), repeat=5)))
    B = np.zeros((3125, N + 1), np.int64)
    for n in range(1, N + 1):
        for k in range(1, N // n + 1):
            if (n * k) % 5 == 0: continue
            if t0 is not None and (n * k) % 5 != t0: continue
            h = H0[k]
            for r in zip(*np.nonzero(h != 0)):
                f = np.array([n % 5, k % 5, r[0], r[1], r[2]])
                B[:, n * k] = (B[:, n * k] + (int(h[r]) % p) * gp[coef5 @ f % 5]) % p
    Bf = B.T.astype(np.float64)
    Tup = np.zeros((625, N + 1), np.float64)
    Tup[:, ::5] = T[:, :N // 5 + 1]
    Z = np.zeros(5 ** 13, dtype=bool)
    ii = np.arange(N + 1)
    for ai in range(625):
        # M[e, t] = Σ_{s1 + 5 s3 = N − t} A[ai, s1] T[e, s3]: convoluzione con Toeplitz, poi t = N − s
        Toep = np.zeros((N + 1, N + 1), np.float64)
        D = ii[None, :] - ii[:, None]                       # s − s5
        m = D >= 0
        Toep[m] = A[ai][D[m]]
        Ms = np.fmod(Tup @ Toep, p)                         # (e, s) con s = s1 + 5 s3
        M = Ms[:, ::-1]                                     # t = N − s
        S = np.fmod(M @ Bf, p)
        idx = ai * 5 ** 9 + np.arange(3125)[None, :] * 625 + np.arange(625)[:, None]
        Z[idx[S == 0]] = True
    Z[0] = False
    return Z

def zeros2(N, t0=None, r0=None, excl4=False):
    Z = None
    for p, g in PRIMES:
        z = zeros_p(N, p, g, t0, r0, excl4)
        Z = z if Z is None else (Z & z)
    return Z
