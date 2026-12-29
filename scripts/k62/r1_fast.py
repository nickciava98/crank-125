"""k62: controllo esatto veloce della famiglia trovata: L = a·c(κ') + j·Q(m), Q(m) = Σ i²·m_i (mod 5) sul
rappresentante canonico (Σ i·m_i ≡ 0) della collana di una taglia. Legge intera per convoluzione:
- collane: legge di Q per k, con programmazione dinamica su (Σm, Σ i m mod 5, Σ i² m mod 5), min = 0 come
  differenza con il traslato diagonale (togliere (1,…,1) conserva Σ i m e Σ i² m mod 5 e toglie 5 alla somma);
- κ': legge di a·c per taglia; terminale di π: F(q) = Π_j C(q^{25^j}) (solo conteggio, forma 0 su ρ)."""
import sys
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto

def all_vec_law(K):
    D = [[[0]*5 for _ in range(5)] for _ in range(K+1)]
    D[0][0][0] = 1
    for i in range(5):
        for k in range(1, K+1):
            for s1 in range(5):
                for s2 in range(5):
                    D[k][s1][s2] += D[k-1][(s1 - i) % 5][(s2 - i*i) % 5]
    return D

def neck_law(K):
    D = all_vec_law(K)
    L = [[0]*5 for _ in range(K+1)]
    for k in range(1, K+1):
        for s2 in range(5):
            L[k][s2] = D[k][0][s2] - (D[k-5][0][s2] if k >= 5 else 0)
    return L

def core_law(N, a):
    LA = [[0]*5 for _ in range(N+1)]
    for s, c in cores_upto(5, N): LA[s][sum(x*y for x, y in zip(a, c[1:])) % 5] += 1
    return LA

def tau_count(NT):
    cores = cores_upto(5, NT)
    F = [1] + [0]*NT; s = 1
    while s <= NT:
        Cs = [0]*(NT+1)
        for sz, c in cores:
            if sz*s <= NT: Cs[sz*s] += 1
        new = [0]*(NT+1)
        for i, x in enumerate(F):
            if x:
                for j in range(NT+1-i): new[i+j] += x*Cs[j]
        F = new; s *= 25
    return F

def law(N, a, j):
    NL = neck_law(N); LA = core_law(N, a); F = tau_count(N // 5)
    LB = [[0]*5 for _ in range(N+1)]
    for n in range(1, N+1):
        for k in range(1, N//n + 1):
            if (n*k) % 5 == 0: continue
            for v in range(5): LB[n*k][(j*v) % 5] += NL[k][v]
    AB = [[0]*5 for _ in range(N+1)]
    for s1 in range(N+1):
        for t in range(N+1-s1):
            for u in range(5):
                if LA[s1][u]:
                    for v in range(5):
                        if LB[t][v]: AB[s1+t][(u+v) % 5] += LA[s1][u]*LB[t][v]
    tot = [0]*5
    for s3 in range(N//5 + 1):
        for u in range(5): tot[u] += F[s3]*AB[N - 5*s3][u]
    return tot

if __name__ == '__main__':
    a = tuple(map(int, sys.argv[1].split(','))); j = int(sys.argv[2])
    for N in map(int, sys.argv[3:]):
        r = law(N, a, j)
        print(N, 5*N+4, 'EQUI' if len(set(r)) == 1 else 'no', r, flush=True)
