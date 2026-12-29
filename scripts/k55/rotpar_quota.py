"""k55: quota di X'_S (S = 19) su cui una rotazione parziale R_v agisce liberamente restando in X'
(rho in D_v, b non costante, immagine con residui <= 3). Pesi: numero di kappa' di taglia S - sum|rho_i|, residuo <= 3."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, "../toolkit")
import ctk
S = int(sys.argv[1]) if len(sys.argv) > 1 else 19
cores = [(s, tuple(c)) for s, c in ctk.cores_upto(5, S)]
size = {c: s for s, c in cores}
kap = Counter(s for s, c in cores if s % 5 != 4)
by = defaultdict(list)
for s, c in cores:
    if s % 5 != 4: by[s].append(c)
def ip(a, b): return sum(x * y for x, y in zip(a, b))
DIRS = {"e0-e1": (1, -1, 0, 0, 0), "e1-e2-e3+e4": (0, 1, -1, -1, 1), "e1+e4-2e0": (-2, 1, 0, 0, 1)}
tot = 0; free = Counter()
def rec(k, left, acc, mu):
    global tot
    if k == 5:
        if mu % 5: return
        w = kap[left]
        if not w: return
        tot += w
        for name, v in DIRS.items():
            N = ip(v, v); lv = sum(i * x for i, x in enumerate(v)) % 5
            b = [ip(r, v) for r in acc]
            if any((x - b[4]) % N for x in b) or (lv * sum((x - b[4]) // N for x in b)) % 5: continue
            if len(set(b)) == 1: continue
            u = [tuple(r[j] + ((b[i - 1] - b[i]) // N) * v[j] for j in range(5)) for i, r in enumerate(acc)]
            if all(size[x] % 5 != 4 for x in u): free[name] += w
        return
    for s in range(left + 1):
        for c in by[s]:
            acc.append(c); rec(k + 1, left - s, acc, mu + k * s); acc.pop()
rec(0, S, [], 0)
print(f"S = {S}: |X'_S| = {tot}")
for name in DIRS: print(f"  v = {name}: elementi su cui R_v e' libera e resta in X': {free[name]} ({100 * free[name] / tot:.2f}%)")
