"""Samples for the independent check V21: base pairs excluded by the CC conditions (with a random lift and the values
L_v, Q_v computed here) and base pairs that survive CC (random lifts, decided by pair_exact2)."""
import sys, pickle, random, numpy as np
sys.argv = ["cc_lift.py", "7", "2301", "../k32/g3_7_2301_L7.pkl", "cc_7_2301", "1"]
import cc_lift as C
t = 7; T2 = 49
S = pickle.load(open("../k32/g3_7_2301_L7.pkl", "rb")); alist = sorted(S); AI = {a: i for i, a in enumerate(alist)}
CORE = C.core_moments(alist); QM = np.load("cc_7_2301_qmom_7_2301.npy")
allb = sorted({b for a in alist for b in S[a]}); QI = {b: i for i, b in enumerate(allb)}
surv = {(tuple(r[0]), tuple(r[1])) for r in pickle.load(open("cc_7_2301_surv.pkl", "rb"))}
allpairs = [(a, b) for a in alist for b in sorted(S[a])]
excl = [p for p in allpairs if p not in surv]
random.seed(57)
w = np.arange(T2); e = w // t; v = w % t
lines = ["# a0 (a_1..a_6) | b0 (sorted) | alpha (a_1..a_6) | beta (per position of b0) | L_0..L_6 | Q_0..Q_6"]
for a0, b0 in random.sample(excl, 30):
    Ahat = np.fft.fft(CORE[AI[a0]].astype(float), axis=1); Bhat = np.fft.fft(QM[QI[b0]].astype(float), axis=1)
    cnt, Y1, Y2 = C.pair_data(Ahat, Bhat)
    x = np.array([random.randrange(t) for _ in range(13)])
    L = []; Q = []
    for q in range(t):
        Se = (e * cnt)[v == q].sum(); See = (e * e * cnt)[v == q].sum()
        Sy = Y1[v == q].sum(0); Sey = (e[:, None] * Y1)[v == q].sum(0); Syy = Y2[v == q].sum(0)
        L.append(int((Se + x @ Sy) % t)); Q.append(int((See + 2 * x @ Sey + x @ Syy @ x) % t))
    lines.append(f"{a0} | {b0} | {tuple(int(z) for z in x[:6])} | {tuple(int(z) for z in x[6:])} | {L} | {Q}")
open("../k58_indipendente/campioni_esclusi.txt", "w").write("\n".join(lines) + "\n")
lines = ["# a0 | b0 | alpha | beta   (base pairs (a0, b0) that survive CC as a pair; the lift is random, not necessarily a CC survivor; every lift of these pairs was decided by the exact test of pair_exact2)"]
for a0, b0 in random.sample(sorted(surv), 6):
    x = [random.randrange(t) for _ in range(13)]
    lines.append(f"{a0} | {b0} | {tuple(x[:6])} | {tuple(x[6:])}")
open("../k58_indipendente/campioni_superstiti.txt", "w").write("\n".join(lines) + "\n")
print("ok", len(excl), len(surv))
