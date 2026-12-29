"""k60: perché Garvan si ferma a 25. In interi esatti.
p(n) = Σ_w a5(n-5w)·p5(w) (nucleo, 5-quoziente). Per n = 25K+24: A0 = Σ_{5∤w} a5(N-w)·p5(w)/5 (N=5K+4),
B = Σ_{5|w} a5(M - w/5... ) secondo il Teorema AB. Qui: (1) valutazioni 5-adiche dei termini di A0 per w;
(2) somme per classi di w mod 5^j: quali sono ≡ 0 mod 5; (3) |B| ≡ [q^M] E5^4·E1^3 (Jacobi) mod 5."""
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 1300
def pinv(n):
    p = [0]*(n+1); p[0] = 1
    for k in range(1, n+1):
        for m in range(k, n+1): p[m] += p[m-k]
    return p
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(n+1-i): c[i+j] += x*b[j]
    return c
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
P = pinv(L); E1 = eul(L); E5 = eul(L, 5)
C = P[:]
for _ in range(5): C = mul(C, E5, L)          # a5
P5 = [1]+[0]*L
for _ in range(5): P5 = mul(P5, P, L)
def v5(x):
    if x == 0: return 99
    v = 0
    while x % 5 == 0: x //= 5; v += 1
    return v
# (3) Jacobi: |B| = [q^M] C·P5_0^(1/5)
Bs = mul(C, [P5[5*j] if 5*j <= L else 0 for j in range(L+1)], L//5)
J = mul(mul(mul(E5, E5, L), mul(E5, E5, L), L), mul(mul(E1, E1, L), E1, L), L)  # E5^4 E1^3
bad = [M for M in range(L//5+1) if (Bs[M]-J[M]) % 5]
print("(3) |B| ≡ [q^M]E5^4E1^3 mod 5 per M ≤", L//5, ": discordanze", len(bad))
jac = [k for k in range(0, 200) if (k*(k+1)//2) % 5 == 3 and (2*k+1) % 5]
print("    termini di Jacobi con esponente ≡ 3 mod 5 e 2k+1 ≢ 0 mod 5 (k < 200):", len(jac))
# (1)-(2) su A0 ai bersagli
print("(1)(2) A0 = Σ_{5∤w} a5(N-w)·p5(w)/5")
for n in range(24, 5*(L//1)+5, 25):
    N = (n-4)//5
    if N > L: break
    K = (n-24)//25
    p_n = None
    terms = {w: C[N-w]*P5[w]//5 for w in range(N+1) if w % 5}
    A0 = sum(terms.values())
    if A0 % 5: continue          # non bersaglio
    vmin = min(v5(t) for t in terms.values() if t)
    nb = sum(1 for t in terms.values() if t and t % 5)
    res = []
    for j in (1, 2, 3):
        cls = {}
        for w, t in terms.items(): cls[w % 5**j] = cls.get(w % 5**j, 0) + t
        res.append(sum(1 for s in cls.values() if s % 5))
    print(f"n={n} K={K} M%5={K%5} |A0|={A0} v5min_termini={vmin} termini≢0={nb}/{len(terms)} "
          f"classi w mod 5,25,125 con somma ≢0 mod 5: {res}")
