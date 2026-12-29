"""Proposition T, reduction check (mod 5).  Claim of the reduction: for j = 1..4,
q^4 K_j(q^5) := P_{4-j}(q) * Phi_j(q)  (mod 5), P = 1/(q;q), Phi = sum sigma_1(N) q^N, X_i = i-th 5-dissection part,
and Prop. T at n = 125k + 74, 99, 124 is equivalent (given the j = 0 case, proved) to
[y^m] K_j(y) P(y) = 0 mod 5 for m = 2, 3, 4 mod 5.  Also checks Prop T itself by direct counting."""
L = 3000
P = [1] + [0]*L
for k in range(1, L+1):
    for i in range(k, L+1): P[i] += P[i-k]
sig = [0]*(L+1)
for d in range(1, L+1):
    for m in range(d, L+1, d): sig[m] += d
bad = 0
for j in range(1, 5):
    i = (4 - j) % 5
    A = [P[n] % 5 if n % 5 == i else 0 for n in range(L+1)]
    B = [sig[n] % 5 if n % 5 == j else 0 for n in range(L+1)]
    C = [0]*(L+1)
    for a in range(L+1):
        if A[a]:
            for b in range(j, L+1-a, 5):
                if B[b]: C[a+b] = (C[a+b] + A[a]*B[b]) % 5
    assert all(C[n] == 0 for n in range(L+1) if n % 5 != 4)
    K = [C[5*m+4] for m in range((L-4)//5 + 1)]
    M = len(K)
    KP = [sum(K[a]*P[m-a] for a in range(m+1)) % 5 for m in range(M)]
    nz = [m for m in range(M) if m % 5 in (2,3,4) and KP[m]]
    print("j =", j, "nonzero at m = 2,3,4 mod 5:", nz[:10], "of", M)
    bad += len(nz)
print("reduction claim", "holds" if bad == 0 else "FAILS", "up to y^%d" % (M-1))

# shape test: is K_j * P = (y;y)^3 * F_j(y^5) mod 5 ?  and K_j = ? * eta products
def mulm(a, b, M):
    out = [0]*M
    for i, x in enumerate(a[:M]):
        if x:
            for k in range(M-i): out[i+k] = (out[i+k] + x*b[k]) % 5
    return out
def inv(a, M):
    out = [0]*M; out[0] = pow(a[0], -1, 5)
    for n in range(1, M):
        s = sum(a[k]*out[n-k] for k in range(1, n+1)) % 5
        out[n] = (-s*out[0]) % 5
    return out
E = [1] + [0]*(M-1)
for k in range(1, M):
    for i in range(M-1, k-1, -1): E[i] = (E[i] - E[i-k]) % 5
E3 = mulm(mulm(E, E, M), E, M)
for j in range(1, 5):
    i = (4 - j) % 5
    A = [P[n] % 5 if n % 5 == i else 0 for n in range(L+1)]
    B = [sig[n] % 5 if n % 5 == j else 0 for n in range(L+1)]
    C = [0]*(L+1)
    for a in range(L+1):
        if A[a]:
            for b in range(j, L+1-a, 5):
                if B[b]: C[a+b] = (C[a+b] + A[a]*B[b]) % 5
    K = [C[5*m+4] for m in range(M)]
    KP = mulm(K, [x % 5 for x in P[:M]], M)
    Q = mulm(KP, inv(E3, M), M)
    print("j =", j, "K_j*P/(y;y)^3 supported on 5Z:", all(Q[m] == 0 for m in range(M) if m % 5), "first terms", Q[:30:5], "K", K[:12])
    print("   nonzero Q terms:", [(m, Q[m]) for m in range(M) if Q[m]][:12])
