"""Precompute the quotient moments of cc_lift for every multiset b0 of a survivor file (same order as cc_lift)."""
import sys, pickle, numpy as np, time
t, n, surv, out, nproc = sys.argv[1:6]
sys.argv = ["cc_lift.py", t, n, surv, out, nproc]
import cc_lift as C
import multiprocessing as mp
if __name__ == "__main__":
    t0 = time.time()
    S = pickle.load(open(surv, "rb"))
    allb = sorted({b for a in S for b in S[a]})
    with mp.get_context("fork").Pool(int(nproc)) as pool: QM = np.stack(pool.map(C.qjob, allb, chunksize=8))
    np.save(out + f"_qmom_{t}_{n}.npy", QM)
    print(len(allb), QM.shape, f"{time.time()-t0:.0f}s")
