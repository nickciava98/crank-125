"""Check parts.c against the Python enumerator: per-partition (c, m) and class histograms."""
import os
import random
import subprocess

from common import HERE, abacus, partitions

exe = os.path.join(HERE, "parts")
subprocess.check_call(["cc", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "parts.c")])
rnd = random.Random(7)
ok = True
for t, n in [(5, 24), (7, 30), (11, 40), (5, 1), (11, 11)]:
    pairs = [[0] + [rnd.randrange(t) for _ in range(t - 1)] + [rnd.randrange(t) for _ in range(t)]
             for _ in range(8)]
    pf = os.path.join(HERE, f"test_pairs_t{t}.txt")
    with open(pf, "w") as fh:
        for pr in pairs:
            fh.write(" ".join(map(str, pr)) + "\n")
    out = subprocess.check_output([exe, str(t), str(n), pf, "1", str(n), "dump"], text=True).splitlines()
    rows = [line for line in out if "|" in line]
    cdata = {}
    for line in rows:
        lp, lc, lm = line.split("|")
        cdata[tuple(map(int, lp.split()))] = (list(map(int, lc.split())), list(map(int, lm.split())))
    pyparts = list(partitions(n))
    hist_py = [[0] * t for _ in pairs]
    mism = 0
    for lam in pyparts:
        c, m = abacus(lam, t)
        if cdata.get(lam) != (c, m):
            mism += 1
        for q, pr in enumerate(pairs):
            s = (sum(x * y for x, y in zip(pr[:t], c)) + sum(x * y for x, y in zip(pr[t:], m))) % t
            hist_py[q][s] += 1
    tot = [line for line in out if line.startswith("total")][0]
    hist_c = [list(map(int, line.split(":")[1].split())) for line in out if line.startswith("pair")]
    good = (mism == 0 and len(cdata) == len(pyparts) and hist_c == hist_py and tot.endswith("badsize 0"))
    ok &= good
    print(f"t={t} n={n}: partitions C={len(cdata)} py={len(pyparts)} per-partition mismatches={mism} "
          f"histograms equal={hist_c == hist_py} [{tot}]")
print("PARTS_TEST", "OK" if ok else "FAIL")
