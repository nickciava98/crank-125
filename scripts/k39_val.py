import sys, subprocess, numpy as np
sys.path.insert(0, "../toolkit")
from ctk import parts, garvan25
POW9 = 5**9
def abacus_pen(lam):
    l = len(lam); B = 5*((l+4)//5) or 5
    cnt5 = [0]*5; q = [0]*5
    for i in range(B, 0, -1):
        li = lam[i-1] if i <= l else 0
        beta = li - i + B; r = beta % 5; lev = beta // 5
        q[r] += lev - cnt5[r]; cnt5[r] += 1
    c = [(cnt5[k]-B//5) % 5 for k in range(5)]
    m = [q[k] % 5 for k in range(5)]
    return c, m
for n in (24, 49):
    Hexp = np.zeros(25*POW9, dtype=np.uint32)
    for lam in parts(n):
        c1,c2 = garvan25(lam); cell = c1*5 + c2
        c, m = abacus_pen(lam)
        idx = (((((((c[1]*5+c[2])*5+c[3])*5+c[4])*5+m[0])*5+m[1])*5+m[2])*5+m[3])*5+m[4]
        Hexp[cell*POW9 + idx] += 1
    subprocess.run(["./k39", str(n), "/tmp/_k39.bin"], check=True)
    Hc = np.fromfile("/tmp/_k39.bin", dtype=np.uint32)
    ok = np.array_equal(Hexp, Hc)
    print(f"n={n}: C==Python {ok}; tot C={Hc.sum()}, exp={Hexp.sum()}; celle non vuote={np.count_nonzero(Hc.reshape(25,-1).sum(1))}")
    if not ok:
        d = np.nonzero(Hexp != Hc)[0]
        print("  primi disaccordi:", d[:5], "exp", Hexp[d[:5]], "C", Hc[d[:5]])
