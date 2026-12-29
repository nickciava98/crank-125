# Row 6: Ramanujan-Watson-Atkin progressions for 5^a, 7^b, 11^c and the exact power that divides p(n) there.
N = 12000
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
    p[n] = s
def v(x, t):
    c = 0
    while x and x % t == 0: x //= t; c += 1
    return c
print("p(124) =", p[124], " p(116) =", p[116], " p(99) =", p[99])
for t, ex in ((5, (1, 2, 3, 4, 5)), (7, (1, 2, 3, 4)), (11, (1, 2, 3))):
    for a in ex:
        T = t**a; r = pow(24, -1, T)
        ns = [T*k + r for k in range(0, (N - r)//T + 1)]
        m = min(v(p[n], t) for n in ns) if ns else None
        expect = a if t != 7 else (a + 2)//2
        print(f"t={t} a={a}: 24n=1 mod {T}: n = {T}k+{r}; first n = {r}; min v_{t}(p(n)) over {len(ns)} values = {m}"
              f" (Watson/Atkin: {expect}); p({r}) has {len(str(p[r]))} digits")
