import sys, numpy as np, r1_plane as R
for N in map(int, sys.argv[1:]):
    Z = R.zeros2(N)
    np.save(f'zerip_{N}.npy', np.packbits(Z))
    print(f"N = {N}: zeri in F_p (due primi) = {int(Z.sum())}", flush=True)
