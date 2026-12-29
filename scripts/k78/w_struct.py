"""Riga 7: struttura di W = V/E (componenti 0 e 1 della 5-dissezione) per le coppie (α, j)."""
import sys
from fractions import Fraction
sys.argv = [sys.argv[0], sys.argv[1] if len(sys.argv) > 1 else '60']
from dissez import run, N, mul, add
p = [0]*(N+1); p[0] = 1
for k in range(1, N+1):
    for m in range(k, N+1): p[m] += p[m-k]
def ratio(x, y):   # x = r·y con r razionale? (in ℤ[ω], base di 4)
    r = None
    for a, b in zip(x, y):
        if b == 0:
            if a != 0: return None
        else:
            q = Fraction(a, b)
            if r is None: r = q
            elif r != q: return None
    return r if r is not None else Fraction(0)
for alpha, j in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 4), (4, 3)):
    _, _, V = run(alpha, j)
    W = [[sum(V[M][i]*p[K-M] for M in range(K+1)) for i in range(4)] for K in range(N+1)]
    f0 = [ratio(W[5*m], W[0]) for m in range(N//5 + 1)]
    f1 = [ratio(W[5*m+1], W[1]) for m in range(N//5)]
    print(f'(α,j)=({alpha},{j}) W0={W[0]} W1={W[1]} f0={[str(x) for x in f0]} f1={[str(x) for x in f1]}', flush=True)
