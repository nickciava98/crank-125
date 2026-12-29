"""k64: R2 = R1' senza i ρ_j (torre) di taglia ≡ 4 (mod 5): su quelli il crank di GKS di ρ_j è un'azione libera che
conserva L (L non dipende dalla torre). Su R2: L è ancora equidistribuita? piani ⟨L0, L′⟩ negli zeri?"""
import sys, ast, numpy as np, r1_plane as R, planes as P
L80 = [a * 5 ** 9 + b * 625 + e for a, b, e in (ast.literal_eval(l) for l in open('../k62/common_14_19_24.txt'))]
for N in map(int, sys.argv[1:]):
    Z = R.zeros2(N, excl4=True)
    np.save(f'zr2_{N}.npy', np.packbits(Z))
    inZ = sum(bool(Z[x]) for x in L80)
    npl = sum(len(P.planes(Z, L0)) for L0 in L80 if Z[L0])
    print(f"N={N}: R2 zeri {int(Z.sum())}, forme di C125 negli zeri {inZ}/80, coppie (L0, L′) con piano {npl}", flush=True)
