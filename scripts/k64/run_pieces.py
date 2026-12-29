"""k64: R1' a N = 119 (n = 599) spezzato per (t0 = nk mod 5, r0 = |ρ0| mod 5): zeri, L_{α,j} negli zeri, piani con L_{1,1}."""
import sys, ast, numpy as np, r1_plane as R, planes as P
N = int(sys.argv[1]); t0 = int(sys.argv[2])
L80 = [a * 5 ** 9 + b * 625 + e for a, b, e in (ast.literal_eval(l) for l in open('../k62/common_14_19_24.txt'))]
for r0 in range(5):
    Z = R.zeros2(N, t0, r0)
    np.save(f'zp_{N}_{t0}_{r0}.npy', np.packbits(Z))
    inZ = sum(bool(Z[x]) for x in L80)
    npl = sum(len(P.planes(Z, L0)) for L0 in L80 if Z[L0])
    print(f"N={N} nk≡{t0} |ρ0|≡{r0}: zeri {int(Z.sum())}, forme di C125 negli zeri {inZ}/80, coppie (L0, L′) con piano {npl}", flush=True)
