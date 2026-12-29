# |R_1| and |A_0| at n=99 (K=3, N=19), |B| at M=3, from generating functions
from math import comb
NM = 40
def series_inv_E(power, nmax, step=1):
    c = [0]*(nmax+1); c[0] = 1
    for _ in range(power):
        for k in range(step, nmax+1, step):
            for i in range(k, nmax+1):
                c[i] += c[i-k]
    return c
def a5(nmax):
    c = series_inv_E(1, nmax)
    for k in range(1, nmax//5+1):
        for _ in range(5):
            for i in range(nmax, 5*k-1, -1):
                c[i] -= c[i-5*k]
    return c
A = a5(NM); P = series_inv_E(1, NM)
neck = [0]*(NM+1)
for t in range(1, NM+1):
    if t % 5: neck[t] = sum((k**3+5*k)//6 for k in range(1, t+1) if t % k == 0)
N = 19
R1 = sum(A[a]*neck[t]*P[(N-a-t)//5] for a in range(N+1) for t in range(N+1-a) if (N-a-t) % 5 == 0)
# A_0: pairs (core, Q) |core|+|Q|=N, 5 not | |Q|, sum i|Q_i| = 0 -> (#5-tuples)/5
Q5 = series_inv_E(5, NM)
A0 = sum(A[a]*Q5[N-a] for a in range(N+1) if (N-a) % 5)//5
M = 3
B = sum(A[a]*Q5[5*(M-a)] for a in range(M+1))
p99 = series_inv_E(1, 99)[99]
print("R1", R1, "A0", A0, "B", B, "A0+B", A0+B, "p(99)/25", p99//25, p99 % 125)
