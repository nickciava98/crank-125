"""Direct check of step 4: F == E(x^5)^5 R(x^5)^6 / E(x^25)^6 * N(z) / (1-11z^5-z^10)^K, z = x R(x^5),
as power series in x up to x^T, coefficients in Q(omega) (Z[y]/(y^5-1) modulo Phi_5), all 126 multisets."""
import itertools
T = 120
def E(T, step=1):
    s = [0]*(T+1); s[0] = 1
    for k in range(1, T//step+1):
        d = step*k
        for i in range(T, d-1, -1): s[i] -= s[i-d]
    return s
def mul(a, b):
    c = [0]*(T+1)
    for i, x in enumerate(a):
        if x:
            for j in range(T+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    b = [0]*(T+1); b[0] = 1
    for i in range(1, T+1): b[i] = -sum(a[j]*b[i-j] for j in range(1, i+1))
    return b
def poch(step, res):
    s = [0]*(T+1); s[0] = 1
    for k in range(1, T//step+1):
        if k % 5 in res:
            d = step*k
            for i in range(T, d-1, -1): s[i] -= s[i-d]
    return s
R5 = mul(poch(5, {1, 4}), inv(poch(5, {2, 3})))
# Y-series: list over degree of [5 ints]
def Ymul(A, B):
    C = [[0]*5 for _ in range(T+1)]
    for i in range(T+1):
        if any(A[i]):
            for j in range(T+1-i):
                if any(B[j]):
                    for s in range(5):
                        if A[i][s]:
                            for t in range(5): C[i+j][(s+t) % 5] += A[i][s]*B[j][t]
    return C
def lift(a): return [[v,0,0,0,0] for v in a]
P = inv(E(T))
E5 = E(T, 5); pre0 = [1]+[0]*T
for _ in range(5): pre0 = mul(pre0, E5)
pref = pre0
for _ in range(6): pref = mul(pref, R5)
iE25 = inv(E(T, 25))
for _ in range(6): pref = mul(pref, iE25)
xR = [0]+R5[:T]                     # z as a series in x
zp = [[1]+[0]*T]
for m in range(1, 70): zp.append(mul(zp[-1], xR))
Dz = [a - 11*b - c for a, b, c in zip(zp[0], zp[5], zp[10])]
iD = inv(Dz)
def eq_mod_phi5(a, b): return all(len(set(x - y for x, y in zip(u, v))) == 1 for u, v in zip(a, b))
ok = True
for ms in itertools.combinations_with_replacement(range(5), 5):
    F = lift(mul(pre0, P))
    for b in ms:
        Pb = [[0]*5 for _ in range(T+1)]
        for k in range(T+1): Pb[k][(b*k) % 5] = P[k]
        F = Ymul(F, Pb)
    e = [ms.count(b) + (b == 0) for b in range(5)]; K = max(e)
    Nz = [[1,0,0,0,0]]
    for b in range(5):
        for _ in range(K - e[b]):
            g = [[1,0,0,0,0], [0]*5, [0]*5]; g[1][b % 5] = -1; g[2][(2*b) % 5] = -1
            new = [[0]*5 for _ in range(len(Nz)+2)]
            for i, u in enumerate(Nz):
                for j, v in enumerate(g):
                    for s in range(5):
                        for t in range(5): new[i+j][(s+t) % 5] += u[s]*v[t]
            Nz = new
    Nx = [[0]*5 for _ in range(T+1)]
    for m, c in enumerate(Nz):
        for i in range(T+1):
            if zp[m][i]:
                for s in range(5): Nx[i][s] += c[s]*zp[m][i]
    rest = pref
    for _ in range(K): rest = mul(rest, iD)
    RHS = Ymul(lift(rest), Nx)
    if not eq_mod_phi5(F, RHS): ok = False; print("FAIL", ms)
print(f"[step4] F == prefactor * N(z)/(1-11z^5-z^10)^K up to x^{T} in Q(w), all 126 multisets: {ok}")
