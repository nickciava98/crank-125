"""k60: fibre di R1' a |T| = t fissato (somma sulle coppie (n,k) con nk = t): σ*(t)·H[N-t], σ*(t) = Σ_{k|t} (k^3+5k)/6.
Se una fibra non è multipla di 5, nessuna azione libera di ℤ/5 su R1' può conservare |T| (né, a maggior ragione, (n,k))."""
exec(open("k60/residuo_r1p.py").read().split("Pl = pinv(L)")[0])
for K in (2, 3, 4, 7, 8, 13):
    N = 5*K+4
    fib = {}
    for t in range(1, N+1):
        if t % 5 == 0: continue
        sg = sum((k**3+5*k)//6 for k in range(1, t+1) if t % k == 0)
        fib[t] = sg*H[N-t]
    nz = sum(1 for v in fib.values() if v % 5)
    nk_nz = sum(1 for t in fib for k in range(1, t+1) if t % k == 0 and ((k**3+5*k)//6*H[N-t]) % 5)
    print(f"K={K}: fibre |T|=t non multiple di 5: {nz} su {len(fib)}; fibre (n,k) non multiple di 5: {nk_nz}")
