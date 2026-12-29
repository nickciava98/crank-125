"""Are the affine CC data S_e, S_y zero on every pair (a0, b0), or only on the level-t survivors?  (t = 5)"""
import sys, pickle, itertools, random, numpy as np
t, n = int(sys.argv[1]), int(sys.argv[2])
allA = [a for a in itertools.product(range(t), repeat=t - 1)]
allB = list(itertools.combinations_with_replacement(range(t), t))
pickle.dump({a: set(allB) for a in allA}, open(f"all_{t}_{n}.pkl", "wb"))
sys.argv = ["cc_lift.py", str(t), str(n), f"all_{t}_{n}.pkl", f"all_{t}_{n}", "4"]
import cc_lift as C
CORE = C.core_moments(allA)
QI = {b: i for i, b in enumerate(allB)}
QM = np.stack([C.qjob(b) for b in allB])
surv = pickle.load(open(f"../k32/g3_{t}_{n}_L{t}.pkl", "rb")) if n == 124 else {}
T2 = t * t; w = np.arange(T2); e = w // t; v = w % t
random.seed(1)
stat = {"surv": [0, 0], "non": [0, 0]}
for ia, a in enumerate(allA):
    Ahat = np.fft.fft(CORE[ia].astype(float), axis=1)
    for b in random.sample(allB, 8):
        Bhat = np.fft.fft(QM[QI[b]].astype(float), axis=1)
        cnt, Y1, Y2 = C.pair_data(Ahat, Bhat)
        Se = [(e * cnt)[v == q].sum() % t for q in range(t)]
        Sy = [Y1[v == q].sum(0) % t for q in range(t)]
        zero = all(x == 0 for x in Se) and all(not y.any() for y in Sy)
        key = "surv" if b in surv.get(a, ()) else "non"
        stat[key][0] += 1; stat[key][1] += zero
print(f"t={t} n={n}: pairs tested (level-t survivors: tested, affine data zero) {stat['surv']}; others {stat['non']}")
