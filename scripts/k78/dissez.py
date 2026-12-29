"""Riga 7, passo modulare di C125: la 5-dissezione di V (V(q) = Σ_M [q^(5M+4)](A_α B_j) q^M).
Aritmetica esatta in ℤ[ω], ω radice primitiva quinta (base 1, ω, ω², ω³; ω⁴ = −1−ω−ω²−ω³).
Controlla: (a) [q^K] V/E = 0 per K ≡ 2, 3, 4 (mod 5) (enunciato di C125, già verificato altrove);
(b) le condizioni che ne seguono sulla 5-dissezione V = Σ_r q^r v_r(q^5): v_4 = 0."""
import sys, itertools
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400       # ordine in q di V
def red(a):  # vettore di 5 coefficienti su 1..ω⁴ → base di 4
    return [a[0]-a[4], a[1]-a[4], a[2]-a[4], a[3]-a[4]]
def wpow(e):
    v = [0]*5; v[e % 5] = 1; return red(v)
def add(x, y): return [x[i]+y[i] for i in range(4)]
def mul(x, y):
    z = [0]*7
    for i in range(4):
        if x[i]:
            for j in range(4): z[i+j] += x[i]*y[j]
    # ω⁴ = −(1+ω+ω²+ω³), ω⁵ = 1, ω⁶ = ω
    w = [z[0]+z[5], z[1]+z[6], z[2], z[3], z[4]]
    return red(w)
Z = [0, 0, 0, 0]
M5 = 5*N + 4                         # ordine necessario in A·B
def run(alpha, j):
    A = [Z[:] for _ in range(M5 + 1)]
    R = 1
    while 2.5*(R-1)**2 <= M5 + 50: R += 1
    for c in itertools.product(range(-R, R+1), repeat=4):
        c4 = -sum(c); cc = list(c) + [c4]
        s2 = sum(x*x for x in cc)
        sz = (5*s2)//2 + sum(i*cc[i] for i in range(5))
        if 0 <= sz <= M5:
            Q = sum(i*i*cc[i] for i in range(5)) % 5
            A[sz] = add(A[sz], wpow(alpha*Q))
    psi = {1: wpow(0), 4: [-1, 0, 0, 0], 2: add(add(wpow(0), wpow(2*j)), wpow(3*j)), 3: add(wpow(j), wpow(4*j))}
    B = [Z[:] for _ in range(M5 + 1)]
    for t in range(1, M5 + 1):
        if t % 5:
            s = Z[:]
            for k in range(1, t + 1):
                if t % k == 0: s = add(s, psi[k % 5])
            B[t] = s
    AB = [Z[:] for _ in range(M5 + 1)]
    for a in range(M5 + 1):
        if any(A[a]):
            for b in range(1, M5 + 1 - a):
                if any(B[b]): AB[a+b] = add(AB[a+b], mul(A[a], B[b]))
    V = [AB[5*m + 4] for m in range(N + 1)]
    # 1/E: partizioni
    p = [0]*(N+1); p[0] = 1
    for k in range(1, N+1):
        for m in range(k, N+1): p[m] += p[m-k]
    bad = [K for K in range(N+1) if K % 5 in (2, 3, 4) and any(sum((V[M][i]*p[K-M] for M in range(K+1)), 0) for i in range(4))]
    v4 = [m for m in range(N+1) if m % 5 == 4 and any(V[m])]
    return bad, v4, V
if __name__ == '__main__':
    for alpha in (1, 2):
        for j in (1, 2):
            bad, v4, V = run(alpha, j)
            print(f'alpha={alpha} j={j} N={N}: K≡2,3,4 con [q^K]V/E≠0: {len(bad)}; m≡4 con v(m)≠0: {len(v4)} (primi {v4[:6]}); V[0..5]={V[:6]}', flush=True)
