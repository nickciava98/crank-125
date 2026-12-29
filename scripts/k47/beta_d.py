import sys
from collections import Counter
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente"); sys.path.insert(0, R + "/scripts/k47")
import ctk, common
from beta_celle import stats
def beta(c):
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    cc, _ = common.core_quotient(list(kap))
    return tuple(ctk.abacus(ctk.from_abacus(list(common.beta_map(cc)), [()] * 5, 5), 5)[0])
sh = Counter()
for size, c in ctk.cores_upto(5, int(sys.argv[1])):
    if size % 5 != 4: continue
    S0 = stats(c); w = ((24 - size) // 5) % 5
    if (S0[2] + w) % 5: continue
    S1 = stats(beta(c))
    sh[(S0[1], (S1[3] - S0[3]) % 5, S0[3])] += 1
for k in sorted(sh): print("c1, delta d, d:", k, sh[k])
