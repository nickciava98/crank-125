# Residui r mod 125 con 125 | p(125k+r) e 125 | c(125k+r), c(n) = F(n+1) - p(n).
# Due metodi per p(n) mod 125: ricorrenza pentagonale di Eulero e prodotto 1/E(q) per serie.
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
M = 125
p = [0]*(N+1); p[0] = 1
for n in range(1, N+1):
    s = 0; k = 1
    while True:
        g1 = k*(3*k-1)//2
        if g1 > n: break
        sg = 1 if k % 2 else -1
        s += sg*p[n-g1]
        g2 = k*(3*k+1)//2
        if g2 <= n: s += sg*p[n-g2]
        k += 1
    p[n] = s % M
# metodo 2 fino a 5000: moltiplicazione per 1/(1-q^m)
L = min(N, 5000)
q = [1]+[0]*L
for m in range(1, L+1):
    for i in range(m, L+1):
        q[i] = (q[i]+q[i-m]) % M
assert q == p[:L+1], "metodi in disaccordo"
F = [0, 1]
for i in range(2, N+2): F.append((F[-1]+F[-2]) % M)
c = [(F[n+1]-p[n]) % M for n in range(N+1)]
K = (N+1)//125
for name, arr in (("p", p), ("c", c)):
    good = [r for r in range(125) if all(arr[125*k+r] == 0 for k in range(K) if 125*k+r <= N)]
    print(f"{name}: residui con 125 | {name}(125k+r) per 125k+r <= {N}: {good}")
    for r in range(125):
        if r not in good:
            k = next(k for k in range(K) if arr[125*k+r] != 0)
            if r in (74, 99, 124) or name == "c" and r in (74, 99):
                print(f"  {name}(125*{k}+{r}) = {arr[125*k+r]} mod 125")
# residui mod 25 e 5 per lo scarto, come controllo
for mod in (5, 25):
    print(f"c: residui mod {mod} con {mod} | c:", [r for r in range(mod) if all(c[mod*k+r] % mod == 0 for k in range((N+1)//mod))])
# controlla anche c(125k+124)/125 e i primi valori esatti
print("F(125)=", F[125], " p(124) mod 125 =", p[124])
