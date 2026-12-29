"""k62: serie A_a (nuclei con carattere), B_j (collane, eccesso ψ), C(q^5); dove si annullano G = A·B e H = A·B·C(q^5)."""
import cmath, sys
from r1_fast import neck_law
from ctk import cores_upto
w = cmath.exp(2j*cmath.pi/5)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
a = (0, 4, 2, 4); j = 1
A = [0]*(N+1)
for s, c in cores_upto(5, N): A[s] += w**(sum(x*y for x, y in zip(a, c[1:])) % 5)
NL = neck_law(N)
beta = [sum(NL[k][v]*w**((j*v) % 5) for v in range(5)) for k in range(N+1)]
B = [0]*(N+1)
for n in range(1, N+1):
    for k in range(1, N//n+1):
        if (n*k) % 5: B[n*k] += beta[k]
C = [0]*(N+1)
for s, c in cores_upto(5, N//5): C[5*s] += 1
def mul(x, y):
    z = [0]*(N+1)
    for i, u in enumerate(x):
        if abs(u) > 1e-12:
            for k in range(N+1-i): z[i+k] += u*y[k]
    return z
G = mul(A, B); H = mul(G, C)
def zero_classes(S, mod):
    return [r for r in range(mod) if all(abs(S[m]) < 1e-6 for m in range(r, N+1, mod))]
print('A_a zero classes mod 25:', zero_classes(A, 25))
print('B zero classes mod 25:', zero_classes(B, 25))
print('G=A·B zero classes mod 25:', zero_classes(G, 25), ' mod 125:', zero_classes(G, 125))
print('H=A·B·C(q^5) zero classes mod 25:', zero_classes(H, 25), ' mod 125:', zero_classes(H, 125))
