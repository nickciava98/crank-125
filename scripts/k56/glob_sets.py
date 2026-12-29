"""k56 (RN-002 di adversarial review, giro 56): l'insieme delle forme a.x globalmente equidistribuite e' lo stesso a ogni n?
Uso: glob_sets.py H24.bin H49.bin H74.bin ... (istogrammi per cella di k39 / gks_small)"""
import sys
import numpy as np
P9 = 5 ** 9
exec(open(__file__.rsplit("/", 1)[0] + "/gks_cells.py").read().split("H = np.fromfile")[0].split("P9 = 5 ** 9")[1])
ref = None
for path in sys.argv[1:]:
    H = np.fromfile(path, dtype=np.uint32).reshape(25, P9).astype(np.int64)
    F = fibres(H.sum(0))
    ok = (F.max(1) == F.min(1)); ok[0] = False
    same = None if ref is None else bool((ok == ref).all())
    if ref is None:
        ref = ok
    print(path, "forme globalmente equidistribuite:", int(ok.sum()), "stesso insieme del primo:", same, flush=True)
