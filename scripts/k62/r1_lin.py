"""k62 (giro 60, riga 15): famiglia R1-lin. Statistiche Z/5-lineari su R1' = {(κ', n, m, ρ0)}:
κ' 5-nucleo (cariche c1..c4), collana di una taglia n con k parti, rappresentante canonico m ∈ N^5 a minimo nullo,
Σm = k, Σ i·m_i ≡ 0 (5 ∤ k), ρ0 5-nucleo (cariche d1..d4); |κ'| + n·k + 5|ρ0| = N (N <= 99: ρ1 = ∅), 5 ∤ nk.
Forma: L = a·c + b·(n, k, m1, m2, m3) + e·d mod 5, 5^13 forme. Somma di caratteri S(a,b,e) = Σ_x ω^{L(x)}
per convoluzione sulle taglie (prodotto matriciale a blocchi). Uscita: forme non costanti con S = 0 (equidistribuite)."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto

def necklace_reps(k):
    out = []
    for m in itertools.product(range(k + 1), repeat=4):
        s = sum(m)
        if s > k: continue
        v = (k - s,) + m
        if min(v) != 0: continue
        if sum(i * v[i] for i in range(5)) % 5: continue
        out.append(v)
    return out

def build(N):
    w = np.exp(2j * np.pi / 5)
    cores = cores_upto(5, N)
    coef4 = np.array(list(itertools.product(range(5), repeat=4)))          # 625 x 4
    A = np.zeros((625, N + 1), complex)                                       # κ'
    for s, c in cores:
        A[:, s] += w ** (coef4 @ np.array(c[1:]) % 5)
    T = np.zeros((625, N // 5 + 1), complex)                                  # ρ0
    for s, c in cores:
        if 5 * s <= N: T[:, s] += w ** (coef4 @ np.array(c[1:]) % 5)
    coef5 = np.array(list(itertools.product(range(5), repeat=5)))            # 3125 x 5
    B = np.zeros((3125, N + 1), complex)
    cnt = 0
    reps = {}
    for n in range(1, N + 1):
        for k in range(1, N // n + 1):
            if (n * k) % 5 == 0: continue
            if k not in reps: reps[k] = necklace_reps(k)
            assert len(reps[k]) == (k ** 3 + 5 * k) // 6
            for m in reps[k]:
                f = np.array([n % 5, k % 5, m[1] % 5, m[2] % 5, m[3] % 5])
                B[:, n * k] += w ** (coef5 @ f % 5)
                cnt += 1
    return A, B, T

def search(N, tol=1e-6):
    A, B, T = build(N)
    total = None
    hits = []
    # M[(a,e), t] = Σ_{s1 + 5 s3 = N - t} A_a(s1) T_e(s3)
    for ai in range(625):
        M = np.zeros((625, N + 1), complex)
        for s3 in range(N // 5 + 1):
            # t = N - 5 s3 - s1  -> M[:, N-5s3-s1] += A[ai,s1]*T[:,s3]
            for s1 in range(N - 5 * s3 + 1):
                if A[ai, s1] != 0:
                    M[:, N - 5 * s3 - s1] += A[ai, s1] * T[:, s3]
        S = M @ B.T                                                          # 625 (e) x 3125 (b)
        if ai == 0: total = S[0, 0].real
        z = np.argwhere(np.abs(S) < tol * max(1, total))
        for ei, bi in z:
            if ai == 0 and ei == 0 and bi == 0: continue
            hits.append((ai, int(bi), int(ei)))
    return total, hits

if __name__ == '__main__':
    for N in map(int, sys.argv[1:]):
        tot, hits = search(N)
        print(f"N = {N} (n = {5*N+4}): |R1'| = {tot:.0f}, forme non nulle con S = 0: {len(hits)}", flush=True)
        with open(f'hits_{N}.txt', 'w') as fh:
            for h in hits: fh.write(f"{h}\n")
