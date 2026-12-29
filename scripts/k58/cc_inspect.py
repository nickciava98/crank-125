import sys, pickle, numpy as np
t, n, surv, out = sys.argv[1:5]
sys.argv = ["cc_lift.py", t, n, surv, out, "1"]
import cc_lift as C
S = pickle.load(open(surv, "rb")); alist = sorted(S)
CORE = C.core_moments(alist); QM = np.load(out + f"_qmom_{t}_{n}.npy")
allb = sorted({b for a in alist for b in S[a]}); QI = {b: i for i, b in enumerate(allb)}
t = int(t); T2 = t * t
def rank_mod(M):
    M = M.copy() % t; r = 0
    rows, cols = M.shape
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i, c]), None)
        if p is None: continue
        M[[r, p]] = M[[p, r]]; M[r] = M[r] * pow(int(M[r, c]), -1, t) % t
        for i in range(rows):
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % t
        r += 1
    return r
import random; random.seed(0)
for ia in random.sample(range(len(alist)), min(6, len(alist))):
    a = alist[ia]; b = sorted(S[a])[0]
    Ahat = np.fft.fft(CORE[ia].astype(float), axis=1); Bhat = np.fft.fft(QM[QI[b]].astype(float), axis=1)
    cnt, Y1, Y2 = C.pair_data(Ahat, Bhat)
    w = np.arange(T2); e = w // t; v = w % t
    print("a0", a, "b0", b, "cnt mod t per w nonzero:", int((cnt % t != 0).sum()))
    for q in range(t):
        Se = (e * cnt)[v == q].sum() % t; See = (e * e * cnt)[v == q].sum() % t
        Sy = Y1[v == q].sum(0) % t; Sey = (e[:, None] * Y1)[v == q].sum(0) % t; Syy = Y2[v == q].sum(0) % t
        print(f"  v={q}: Se={Se} See={See} Sy={Sy.tolist()} Sey={Sey.tolist()} rank Syy={rank_mod(Syy)}")
