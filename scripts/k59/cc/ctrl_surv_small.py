"""Control input for cc_lift with the reductions of g11 (t = 5, n = 124, K = 25 too large for pk.c): Galois-normal,
phase-normal a, conjugation weight, zero sets in two primes computed directly; written in the slice format of g11.
Usage: ctrl_surv_small.py t n"""
import sys, os
import numpy as np
t, n = int(sys.argv[1]), int(sys.argv[2])
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = ["g11.py", str(t), str(n), "0", "1"]
src = open(os.path.join(HERE, "..", "g11.py")).read().split('if __name__ == "__main__":')[0]
src = src.replace('LIB = ctypes.CDLL(', 'LIB = None and ctypes.CDLL(')
src = src.replace('LIB.pairtest.restype = ctypes.c_long', '')
src = src.replace('LIB.pairtest.argtypes = ', '_unused = ')
src = src.replace('assert K * (QS[0] - 1) ** 2 < 2 ** 32', 'pass')
src = src.replace("HERE = os.path.dirname(os.path.abspath(__file__))", "HERE = " + repr(os.path.join(HERE, "..")))
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__))
a = AF.copy()
nz = a != 0
first = np.where(nz.any(1), a[np.arange(len(a)), nz.argmax(1)], 1)
a = a[first == 1]
ws = conj_weight(a)
a, ws = a[ws > 0], ws[ws > 0]
za, zb = [], []
for i in range(len(a)):
    ok = np.ones(NB, dtype=bool)
    for P, g, W in zip(PS, GP, WP):
        ok &= (W @ direct_T(a[i], P, g)) % P == 0
    za += [i] * int(ok.sum()); zb += np.nonzero(ok)[0].tolist()
za = np.array(za, dtype=np.int64)
od = os.path.join(HERE, "..", f"out{t}_{n}")
os.makedirs(od, exist_ok=True)
np.savez(os.path.join(od, "s_all.npz"), A=a[za], B=np.array(zb, dtype=np.int64), WT=ws[za], NA=len(a),
         NAW=int(ws.sum()), NUNIV=0, NHITS=0, UNIVA=np.zeros((0, D), dtype=np.int64))
print(len(a), "tested a's,", len(zb), "zero pairs")
