"""k64 (riga 6): sollevamenti mod 25 della terza coordinata su R1'. L̃ = Σ a_i c_i(κ') + Σ b_i m_i (mod 25), con
a_i ≡ α i², b_i ≡ j i² (mod 5) (a_0 = 0): L̃ mod 5 = L_{α,j}. Se L̃ è equidistribuita mod 25 su R1'(K) per K ≡ 23 (mod 25),
(L̃ mod 5, ⌊L̃/5⌋) è una terza e una quarta coordinata insieme (un crank Z/25 sopra Garvan sul pezzo R1').
Somma di caratteri con ζ25 in F_p (p ≡ 1 mod 25): S(a, b) = Σ_{s + t + 5u = N} Ã_a(s) B̃_b(t) F(u), F = Π_j C(q^{25^j}) (torre),
B̃_b(t) = Σ_{nk = t, 5∤t} [x^k] (1 − x^5 ζ^{Σb}) (1/5) Σ_s Π_i 1/(1 − x ζ^{b_i} ω^{s i}). Equidistribuita mod 25 ⟺ S_k = 0 per
k = 1..24; i k multipli di 5 sono la condizione mod 5 (vera, Teorema R1-Q); per gli altri k si prova k = 1 in F_p su
tutti i sollevamenti, poi tutti i k e un secondo primo sui sopravvissuti."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
P25 = [(1048051, 197423), (1047751, 1013489)]

def series_tables(N, p, g, alpha, j, avecs, bvecs):
    z = [pow(g, e, p) for e in range(25)]                       # ζ25^e
    om = [z[5 * e % 25] for e in range(5)]                      # ω^e = ζ^{5e}
    inv5 = pow(5, -1, p)
    cores = cores_upto(5, N)
    C = np.array([np.array(c) for _, c in cores]); sz = np.array([s for s, _ in cores])
    zt = np.array(z, dtype=np.int64)
    A = np.zeros((len(avecs), N + 1), dtype=np.int64)
    E = (avecs @ C.T) % 25                                       # (na, ncores)
    for col in range(len(cores)):
        A[:, sz[col]] = (A[:, sz[col]] + zt[E[:, col]]) % p
    # torre F(u) = Π_j C(q^{25^j}) contata (u = |π|)
    U = N // 5
    cc = np.zeros(U + 1, dtype=object)
    for s, _ in cores:
        if s <= U: cc[s] += 1
    F = [1] + [0] * U; sc = 1
    while sc <= U:
        new = [0] * (U + 1)
        for i, x in enumerate(F):
            if x:
                for jj in range(0, U + 1 - i, sc): new[i + jj] += x * int(cc[jj // sc])
        F = new; sc *= 25
    F = np.array([x % p for x in F], dtype=np.int64)
    # collane: per ogni b, serie in x fino a N
    B = np.zeros((len(bvecs), N + 1), dtype=np.int64)
    for bi, b in enumerate(bvecs):
        tot = [0] * (N + 1)
        for s in range(5):
            ser = [1] + [0] * N
            for i in range(5):
                r = z[int(b[i]) % 25] * om[s * i % 5] % p          # 1/(1 − x r)
                for k in range(1, N + 1): ser[k] = (ser[k] + r * ser[k - 1]) % p
            for k in range(N + 1): tot[k] = (tot[k] + ser[k]) % p
        tot = [x * inv5 % p for x in tot]
        d = z[int(sum(b)) % 25]
        neck = [(tot[k] - (d * tot[k - 5] if k >= 5 else 0)) % p for k in range(N + 1)]
        for n in range(1, N + 1):
            for k in range(1, N // n + 1):
                if (n * k) % 5: B[bi, n * k] = (B[bi, n * k] + neck[k]) % p
    return A, B, F

def lifts(alpha, j):
    sq = [i * i % 5 for i in range(5)]
    av = np.array([[0] + [(alpha * sq[i] + 5 * e[i - 1]) % 25 for i in range(1, 5)] for e in itertools.product(range(5), repeat=4)])
    bv = np.array([[(j * sq[i] + 5 * e[i]) % 25 for i in range(5)] for e in itertools.product(range(5), repeat=5)])
    return av, bv

def charsum(N, p, g, alpha, j, av, bv):
    A, B, F = series_tables(N, p, g, alpha, j, av, bv)
    # M[a, t] = Σ_{s + 5u = N − t} A[a, s] F[u]
    Fu = np.zeros(N + 1, dtype=np.int64); Fu[::5] = F[:N // 5 + 1]
    M = np.zeros_like(A)
    for i in np.nonzero(Fu)[0]:
        M[:, i:] = (M[:, i:] + A[:, :N + 1 - i] * int(Fu[i])) % p       # (A * Fu)[s'] , s' = s + 5u
    Mr = M[:, ::-1].astype(np.float64)                                     # indice t = N − s'
    return np.fmod(Mr @ B.T.astype(np.float64), p)                         # (na, nb)

if __name__ == '__main__':
    N = int(sys.argv[1])
    for alpha in range(1, 5):
        for j in range(1, 5):
            av, bv = lifts(alpha, j)
            ok = None
            for p, g in P25:
                S = charsum(N, p, g, alpha, j, av, bv)
                ok = (S == 0) if ok is None else ok & (S == 0)
            print(f"N={N} α={alpha} j={j}: sollevamenti mod 25 con S_1 = 0 in due primi: {int(ok.sum())} su {ok.size}", flush=True)
            np.save(f'r1m25_{N}_{alpha}{j}.npy', np.argwhere(ok))
