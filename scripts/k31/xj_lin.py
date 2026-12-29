"""Residue X_j of the 25-cores (S = j != 0 mod 5): pairs (kappa', (kappa_0..kappa_4)) of 5-cores with
|kappa'| + S = n', n' = 24 mod 25.  Search the symmetric linear statistics
   s = a . c(kappa') + b . sum_r c(kappa_r)   (mod 5), c = GKS charge vector n (sum 0), a, b in F_5^5/(1,..,1),
for equidistribution mod 5 on the 5-tuples (equivalently on the necklaces, 5 not dividing S), per class j.
Sum = [q^n'] C_a(q)_{(4-j)} * (C_b(q)^5)_j, with C_a(q) = sum_{5-cores} q^|k| w^{a.c(k)}; computed in F_P, P = 1 mod 5,
zeros confirmed with a second prime.  Usage: python3 xj_lin.py nmax"""
import sys, itertools
import numpy as np
nmax = int(sys.argv[1])
# 5-cores via charge vectors n in Z^5, sum 0: |k| = 5/2 |n|^2 + b.n, b = (0,1,2,3,4)
cores = []
R = 6
for n in itertools.product(range(-R, R+1), repeat=4):
    v = list(n) + [-sum(n)]
    size = (5*sum(x*x for x in v))//2 + sum(i*x for i, x in enumerate(v))
    if size <= nmax: cores.append((size, tuple(v)))
# sanity: counts match a5
num = [0]*(nmax+1); num[0] = 1
for m in range(1, nmax//5+1):
    for _ in range(5):
        for i in range(nmax, 5*m-1, -1): num[i] -= num[i-5*m]
for m in range(1, nmax+1):
    for i in range(m, nmax+1): num[i] += num[i-m]
cnt = [0]*(nmax+1)
for s, _ in cores: cnt[s] += 1
assert cnt == num, "core enumeration incomplete"
def prime_1mod5(start):
    p = start
    while True:
        p -= 1
        if p % 5 == 1 and all(p % d for d in range(2, int(p**0.5)+1)): return p
Ps = [prime_1mod5(2**31), prime_1mod5(2**30)]
def run(P):
    g = next(pow(h, (P-1)//5, P) for h in range(2, 100) if pow(h, (P-1)//5, P) != 1)
    W = [pow(g, e, P) for e in range(5)]
    reps = [a for a in itertools.product(range(5), repeat=5) if a[0] == 0]  # modulo (1,...,1)
    ser = {}
    for a in reps:
        s = [0]*(nmax+1)
        for size, v in cores:
            s[size] = (s[size] + W[sum(x*y for x, y in zip(a, v)) % 5]) % P
        ser[a] = s
    def mul(x, y):
        out = [0]*(nmax+1)
        for i, u in enumerate(x):
            if u:
                for k in range(nmax+1-i): out[i+k] = (out[i+k] + u*y[k]) % P
        return out
    pow5 = {}
    for b in reps:
        s = ser[b]; t = mul(s, s); t = mul(t, t); pow5[b] = mul(t, s)
    zeros = {}
    for nn in [x for x in (24, 49, 74, 99) if x <= nmax]:
        for j in range(1, 5):
            for a in reps:
                A = ser[a]
                for b in reps:
                    B = pow5[b]
                    tot = sum(A[nn-S] * B[S] for S in range(j, nn+1, 5) if (nn - S) % 5 == (4 - j) % 5) % P
                    if tot == 0: zeros.setdefault((nn, j), set()).add((a, b))
    return zeros
Z1 = run(Ps[0]); Z2 = run(Ps[1])
for key in sorted(set(Z1) | set(Z2)):
    z = Z1.get(key, set()) & Z2.get(key, set())
    print(key, "zeros (both primes):", len(z), sorted(z)[:4])
ns = sorted({k[0] for k in Z1})
for j in range(1, 5):
    common = None
    for nn in [x for x in (24, 49, 74, 99) if x <= nmax]:
        z = Z1.get((nn, j), set()) & Z2.get((nn, j), set())
        common = z if common is None else common & z
    print("class j =", j, "statistics equidistributed at every n' checked:", len(common or []), sorted(common or [])[:6])
