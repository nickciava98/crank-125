"""Positive control: every level-t^2 zero (a mod t^2, multiset b mod t^2) of k32/g3 must satisfy the CC conditions
L_v = Q_v = 0 (mod t) of cc_lift at its own lift x = (alpha, beta).  Usage: cc_control.py t n L_t.pkl L_t2.pkl prefix"""
import sys, pickle, numpy as np
from collections import defaultdict
t, n, l1, l2, pre = sys.argv[1:6]
sys.argv = ["cc_lift.py", t, n, l1, pre, "1"]
import cc_lift as C
t = int(t); T2 = t * t
S = pickle.load(open(l1, "rb")); alist = sorted(S); AI = {a: i for i, a in enumerate(alist)}
CORE = C.core_moments(alist); QM = np.load(pre + f"_qmom_{t}_{n}.npy")
allb = sorted({b for a in alist for b in S[a]}); QI = {b: i for i, b in enumerate(allb)}
L2 = pickle.load(open(l2, "rb"))
groups = defaultdict(list)
for a, bs in L2.items():
    a0 = tuple(x % t for x in a); al = tuple(x // t for x in a)
    for B in bs:
        Bs = sorted(B, key=lambda x: (x % t, x))
        groups[(a0, tuple(x % t for x in Bs))].append(al + tuple(x // t for x in Bs))
tot = bad = 0; w = np.arange(T2); e = w // t; v = w % t
for (a0, b0), xs in groups.items():
    Ahat = np.fft.fft(CORE[AI[a0]].astype(float), axis=1); Bhat = np.fft.fft(QM[QI[b0]].astype(float), axis=1)
    cnt, Y1, Y2 = C.pair_data(Ahat, Bhat)
    X = np.array(xs, dtype=np.int64)
    for q in range(t):
        Se = (e * cnt)[v == q].sum(); See = (e * e * cnt)[v == q].sum()
        Sy = Y1[v == q].sum(0); Sey = (e[:, None] * Y1)[v == q].sum(0); Syy = Y2[v == q].sum(0)
        Lv = (Se + X @ Sy) % t; Qv = (See + 2 * X @ Sey + np.einsum('ni,ij,nj->n', X, Syy, X)) % t
        badq = (Lv != 0) | (Qv != 0)
        if q == 0: allbad = badq
        else: allbad |= badq
    tot += len(X); bad += int(allbad.sum())
print(f"level-t^2 zeros checked {tot} over {len(groups)} pairs (a0, b0); violating the CC conditions: {bad}")
