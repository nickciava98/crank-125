# EQUI lines (exact-check output) -> jobs files for p15lr.  args: exact.txt n M K prefix
# Relations mod 5 (all partitions of 24, 99, 124; see relcheck): u1 = nlam + 2 sumsq + c0 + 3 c1 + c2,
# u2 = 3 nlam + sumsq + 2 c0 + 2 c1 + c3.  Pivots 12 (c2), 13 (c3) and the first j with (Lbar - Lbar12 u1 - Lbar13 u2)_j != 0.
import sys
U1 = [0]*8 + [1, 2, 1, 3, 1, 0, 0]
U2 = [0]*8 + [3, 1, 2, 2, 0, 1, 0]
ex, n, M, K, pre = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
L = [l.split()[0] for l in open(ex) if ' EQUI' in l]
jobs = []
for s in L:
    v = list(map(int, s.split(','))); lb = [x % 5 for x in v]
    w = [(lb[k] - lb[12]*U1[k] - lb[13]*U2[k]) % 5 for k in range(15)]
    j = next((k for k in range(15) if w[k]), None)
    if j is None: print("line in R + 0:", s, file=sys.stderr); continue
    jobs.append(f"{s} {j} 12 13 l{n}core_{M}/{s}.txt")
for i in range(0, len(jobs), K):
    with open(f"{pre}_{i//K:03d}.jobs", "w") as f: f.write("\n".join(jobs[i:i+K]) + "\n")
print(len(jobs), "jobs in", (len(jobs) + K - 1)//K, "files")
