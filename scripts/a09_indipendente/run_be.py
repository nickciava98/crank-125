import time
from collections import Counter
from common import *

t0 = time.time()
def words(s):
    if s == 0:
        yield ""
        return
    for w in words(s - 1):
        yield "1" + w
    if s >= 2:
        for w in words(s - 2):
            yield "2" + w
W = sorted(words(24))
assert len(W) == 75025 == len(set(W))
nord = 0
nearly = 0
for w in W:
    tails = [len(p) for p in w.split("2")[1:]]
    if all(tails[i] <= tails[i + 1] for i in range(len(tails) - 1)):
        nord += 1
    tt = tails[:-1]
    if all(tt[i] <= tt[i + 1] for i in range(len(tt) - 1)):
        nearly += 1
print("(b) words sum 24:", len(W), "ordered:", nord, "tails nondecr except last:", nearly)

# (e): K=0, one cell = W_24, piece = whole word, key = the word
m = 75025 // 25
Vv = Counter()
nonord = []
for w in W:
    if is_ordered(w):
        Vv[sigma25(psi(w))] += 1
    else:
        nonord.append(w)
assert all(Vv[i] <= m for i in range(25))
comp = []
for i in range(25):
    comp += [i] * (m - Vv[i])
assert len(comp) == len(nonord)
s = dict(zip(sorted(nonord), comp))
cls = Counter(s.values())
print("(e) V counts:", [Vv[i] for i in range(25)])
print("(e) classes of s on E_24:", [cls[i] for i in range(25)], "target", (75025 - 1575) / 25,
      "ok", all(cls[i] == (75025 - 1575) // 25 for i in range(25)))
print("time %.1fs" % (time.time() - t0))
