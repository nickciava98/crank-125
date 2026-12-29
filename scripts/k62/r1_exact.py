"""k62: controllo esatto (interi) delle forme R1-lin: legge di L mod 5 su R1'(N) per convoluzione delle leggi intere
dei tre pezzi (κ', collana, ρ0 + torre ρ1, ρ2 ... per N grandi: qui il terminale di π intero, F(q) = Π_j C(q^{25^j}))."""
import sys, itertools
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
from r1_lin import necklace_reps

def dig(i, d):
    out = []
    for _ in range(d): out.append(i % 5); i //= 5
    return tuple(reversed(out))

_cache = {}
def laws(N, a, b, e):
    cores = cores_upto(5, N)
    LA = [[0]*5 for _ in range(N+1)]
    for s, c in cores: LA[s][sum(x*y for x, y in zip(a, c[1:])) % 5] += 1
    # terminale di π: ρ0 con le cariche (forma e), torre ρ1, ρ2 ... (forma 0): |τ| = |ρ0| + 25|ρ1| + 625|ρ2| ...
    NT = N // 5
    LT = [[0]*5 for _ in range(NT+1)]
    tower = [1] + [0]*NT                      # Π_{j>=1} C(q^{25^j})
    s = 25
    while s <= NT:
        Cs = [0]*(NT+1)
        for sz, c in cores:
            if sz*s <= NT: Cs[sz*s] += 1
        new = [0]*(NT+1)
        for i, x in enumerate(tower):
            if x:
                for j in range(NT+1-i): new[i+j] += x*Cs[j]
        tower = new; s *= 25
    for sz, c in cores:
        if sz <= NT:
            v = sum(x*y for x, y in zip(e, c[1:])) % 5
            for j in range(NT+1-sz): LT[sz+j][v] += tower[j]
    LB = [[0]*5 for _ in range(N+1)]
    for n in range(1, N+1):
        for k in range(1, N//n+1):
            if (n*k) % 5 == 0: continue
            reps = _cache.setdefault(k, necklace_reps(k))
            for m in reps:
                f = (n % 5, k % 5, m[1], m[2], m[3])
                LB[n*k][sum(x*y for x, y in zip(b, f)) % 5] += 1
    tot = [0]*5
    for s3 in range(NT+1):
        for s1 in range(N - 5*s3 + 1):
            t = N - 5*s3 - s1
            for u in range(5):
                if not LA[s1][u]: continue
                for v in range(5):
                    if not LT[s3][v]: continue
                    x = LA[s1][u]*LT[s3][v]
                    for z in range(5):
                        if LB[t][z]: tot[(u+v+z) % 5] += x*LB[t][z]
    return tot

if __name__ == '__main__':
    forms = [tuple(map(int, l.strip('()\n').split(','))) for l in open(sys.argv[1]) if l.strip()]
    Ns = list(map(int, sys.argv[2:]))
    for ai, bi, ei in forms:
        a, b, e = dig(ai, 4), dig(bi, 5), dig(ei, 4)
        res = [laws(N, a, b, e) for N in Ns]
        ok = all(len(set(r)) == 1 for r in res)
        print(a, b, e, 'EQUI' if ok else 'no', [r for r in res], flush=True)
