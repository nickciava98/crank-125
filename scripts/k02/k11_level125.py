# Row 2 (family GKS-lin), level 125.  Input: the exact level-25 survivors (a25, multiset b25) from k06.
# Lifts: a = a25 + 25 a'' (a'' in F_5^4 on c1..c4), b = b25 + 25 b'' (b'' in F_5^5).  With omega -> g (order 125
# in F_P) and zeta = g^25:  V(a, b) = sum_{y, x} W[y, x] zeta^(a''.y + b''.x),  W[y, x] = sum_j U[j, y] R[j, x],
# U[j, y] = sum_{|c| = n-5j, (c1..c4) = y mod 5} g^(a25.c),  R[j, x] = sum_{|m| = j, m = x mod 5} prod p(m_i) g^(b25_i m_i).
# One 9-dimensional DFT per b25 gives all 5^9 lifts.  Float64 arithmetic modulo P < 2^21 is exact (products < 2^42,
# sums of <= 25 terms < 2^47).  Zeros mod P are rechecked modulo a second prime and then exactly in Z[omega].
import sys, pickle, itertools, time, numpy as np
from k04_gks import Exact, is_zero
from k05_level import small_primes
def root125(P):
    for h in range(2, 10**6):
        g = pow(h, (P-1)//125, P)
        if pow(g, 25, P) != 1: return g
def dft5(A, axis, zeta, P):
    zs = [pow(zeta, e, P) for e in range(5)]
    parts = []
    for u in range(5):
        acc = np.zeros_like(np.take(A, 0, axis=axis))
        for x in range(5):
            acc = np.fmod(acc + np.take(A, x, axis=axis) * float(zs[(u*x) % 5]), P)
        parts.append(acc)
    return np.stack(parts, axis=axis)
def main(n, part=0, parts=1):
    ex = Exact(n); J = ex.J
    S = pickle.load(open(f"cache/k06_{n}_25.pkl", "rb"))
    S = [(tuple(int(v) for v in a), tuple(int(v) for v in b)) for a, b in S]
    A = sorted({a for a, _ in S})
    units = [u for u in range(25) if u % 5]
    stab = [1, 6, 11, 16, 21]                       # units fixing every a25 = 5*l (mod 25)
    reps = sorted({min(tuple((u*x) % 25 for x in a) for u in units) for a in A})
    for a in A: assert all(x % 5 == 0 for x in a)
    jobs = []
    for a0 in reps:
        Ba = {b for a, b in S if a == a0}
        for u in units:   # unit compatibility of the survivor set
            ua = tuple((u*x) % 25 for x in a0)
            assert {b for a, b in S if a == ua} == {tuple(sorted((u*x) % 25 for x in b)) for b in Ba}
        orb = set(); breps = []
        for b in sorted(Ba):
            if b in orb: continue
            breps.append(b); orb |= {tuple(sorted((u*x) % 25 for x in b)) for u in stab}
        jobs += [(a0, b) for b in breps]
    print(f"n={n}: {len(S)} level-25 survivors; {len(reps)} lines a25 up to units; {len(jobs)} pairs up to units", flush=True)
    P = small_primes(1)[0]; g = root125(P); zeta = pow(g, 25, P)
    gp = [pow(g, e, P) for e in range(125)]
    Ucache = {}
    def Umat(a0):
        if a0 not in Ucache:
            U = np.zeros((J+1, 5, 5, 5, 5))
            for c, sz in ex.C:
                idx = ((n - sz)//5,) + tuple(x % 5 for x in c[1:])
                U[idx] = (U[idx] + gp[sum(x*y for x, y in zip(a0, c)) % 125]) % P
            Ucache[a0] = U.reshape(J+1, 625)
        return Ucache[a0]
    p = [x % P for x in ex.p]
    P2 = 1073740501; g2 = pow(next(h for h in range(2, 10**6) if pow(pow(h, (P2-1)//125, P2), 25, P2) != 1), (P2-1)//125, P2)
    cand_total = 0; exact_zero = []; t0 = time.time()
    jobs = jobs[part::parts]
    for bi, (a0, b) in enumerate(jobs):
        U2 = Umat(a0)
        # R[j, x0..x4]
        R = np.zeros((J+1,) + (1,)*0)
        R = np.zeros((J+1,)); R[0] = 1.0; R = R.reshape(J+1, 1)
        for i in range(5):
            Ai = np.zeros((J+1, 5))
            for m in range(J+1): Ai[m, m % 5] = (p[m] * gp[(b[i]*m) % 125]) % P
            new = np.zeros((J+1, R.shape[1], 5))
            for j1 in range(J+1):
                for m in range(J+1-j1):
                    if Ai[m].any():
                        new[j1+m] = np.fmod(new[j1+m] + R[j1][:, None] * Ai[m][None, :], P)
            R = new.reshape(J+1, -1)
        W = np.fmod(U2.T @ R, P).reshape((5,)*9)            # (y1..y4, x0..x4)
        for ax in range(9): W = dft5(W, ax, zeta, P)
        zs = np.argwhere(W == 0)
        cand_total += len(zs)
        for z in zs:
            a2 = (0,) + tuple((a0[i+1] + 25*int(z[i])) % 125 for i in range(4))
            b2 = tuple((b[i] + 25*int(z[4+i])) % 125 for i in range(5))
            # second prime, direct evaluation
            val = 0
            T = [0]*(J+1); Pb = [0]*(J+1)
            for c, sz in ex.C:
                T[(n-sz)//5] = (T[(n-sz)//5] + pow(g2, sum(x*y for x, y in zip(a2, c)) % 125, P2)) % P2
            Pb = [1] + [0]*J
            for i in range(5):
                f = [ex.p[m] % P2 * pow(g2, (b2[i]*m) % 125, P2) % P2 for m in range(J+1)]
                Pb = [sum(Pb[k]*f[j-k] for k in range(j+1)) % P2 for j in range(J+1)]
            if sum(T[j]*Pb[j] for j in range(J+1)) % P2 == 0:
                if is_zero(ex.V(a2, b2, 125), 125): exact_zero.append((a2, b2))
        if bi % 500 == 0:
            print(f"  {bi}/{len(jobs)} b25 done, screened zeros so far {cand_total}, exact {len(exact_zero)}  [{time.time()-t0:.0f}s]", flush=True)
    print(f"n={n} level 125: {len(jobs)} pairs x 5^9 lifts (all others by units) tested; zeros mod P {cand_total}; "
          f"exact zeros of V_125: {len(exact_zero)}", flush=True)
    for a, b in exact_zero[:20]: print("   CRANK mod 125?  a =", a, " b =", b)
    pickle.dump(exact_zero, open(f"cache/k11_{n}_{part}_{parts}.pkl", "wb"))
if __name__ == "__main__":
    main(int(sys.argv[1]), *(int(x) for x in sys.argv[2:4]))
