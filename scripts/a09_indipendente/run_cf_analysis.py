import pickle
from collections import Counter
from common import fib_words
N = fib_words(60)
SZ = {1: 75025, 2: 75025 ** 2}
for n in (49, 74):
    cells = pickle.load(open("cells_%d.pkl" % n, "rb"))
    by = Counter(v[0] for v in cells.values())
    mx = {}
    over = 0
    ratio = 0
    for sk, v in cells.items():
        nb, k = v[0], v[1]
        m = SZ[nb] // 25
        mx[nb] = max(mx.get(nb, 0), k)
        ratio = max(ratio, k / m)
        if k > m:
            over += 1
    print("(c) n=%d cells_with_ordered=%d (1-block %d, 2-block %d) max_ordered 1-block=%s (m=3001) 2-block=%s (m=225150025) max_ratio=%.6g cells_over_m=%d ordered_total=%d"
          % (n, len(cells), by[1], by[2], mx.get(1), mx.get(2), ratio, over, sum(v[1] for v in cells.values())))
cells = pickle.load(open("cells_49.pkl", "rb"))
tot = [0] * 25
sizeord = 0
neg = 0
with open("f_cells49_comp.txt", "w") as f:
    f.write("# skeleton nblocks n_ordered Comp[0..24]\n")
    for sk in sorted(cells):
        nb, k, h = cells[sk]
        m = SZ[nb] // 25
        comp = [m - h[i] for i in range(25)]
        neg += sum(1 for x in comp if x < 0)
        sizeord += SZ[nb]
        tot = [a + b for a, b in zip(tot, comp)]
        f.write("%s %d %d %s\n" % (sk, nb, k, " ".join(map(str, comp))))
F50 = N[49]
assert F50 == 12586269025
rest = F50 - sizeord
print("(f) cells_with_ordered=%d negative_comp=%d sum|C| over them=%d rest=%d rest%%25=%d" % (len(cells), neg, sizeord, rest, rest % 25))
print("(f) sum of Comp over cells with ordered, per residue:", tot)
cls = [t + rest // 25 for t in tot]
print("(f) class per residue on E_49:", sorted(set(cls)), "target (F50-p49)/25 =", (F50 - 173525) / 25)
