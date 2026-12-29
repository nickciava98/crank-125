"""Exact-cover test for the planner (13/12/2026). Hard size vectors H = those with no singleton plan (C+C or C+CG);
find disjoint clusters (plans with a moving unit) covering H; the rest gets singleton plans. ILP (CBC via pulp).
Usage: uv run --with pulp --with numpy python cover.py N"""
import sys
from collections import Counter
import planner as pl
from ctk import cores_upto

N = int(sys.argv[1])
cnt = Counter(s for s, c in cores_upto(5, N))
a5 = [cnt[i] for i in range(N + 1)]
S = list(pl.compositions(N, 6))
single = lambda s: sum(1 for x in s if x % 5 == 4) >= 2 or any(x % 25 == 24 for x in s)
H = [s for s in S if not single(s)]
print('N=%d: %d size vectors, hard %d (weight %d)' % (N, len(S), len(H), sum(pl.prod(a5[x] for x in s) for s in H)), flush=True)
P = [p for p in pl.plans() if any(u[0] in ('B', 'BG') for u in p)]
clusters = {}
for p in P:
    for s in H:
        if pl.applicable(p[0], s) and pl.applicable(p[1], s):
            cl = frozenset(pl.cluster(p, s))
            if cl in clusters:
                continue
            if all(pl.applicable(p[0], t) and pl.applicable(p[1], t) for t in cl):
                clusters[cl] = p
for p in pl.rot_plans():
    for s in H:
        if pl.rot_applicable(p, s):
            cl = frozenset(pl.rot_cluster(p, s))
            if cl not in clusters and all(pl.rot_applicable(p, t) for t in cl):
                clusters[cl] = p
print('candidate clusters touching H:', len(clusters), flush=True)
Hs = set(H)
cov = Counter()
for cl in clusters:
    for t in cl:
        if t in Hs:
            cov[t] += 1
unc = [s for s in H if cov[s] == 0]
print('hard vectors in no applicable cluster:', len(unc), Counter(tuple(sorted(x % 5 for x in s)) for s in unc).most_common(6), flush=True)
if unc:
    sys.exit(0)
import pulp
prob = pulp.LpProblem('cover', pulp.LpMinimize)
cl_list = list(clusters)
x = [pulp.LpVariable('x%d' % i, cat='Binary') for i in range(len(cl_list))]
prob += pulp.lpSum(x)
member = {}
for i, cl in enumerate(cl_list):
    for t in cl:
        member.setdefault(t, []).append(i)
for t, idx in member.items():
    if t in Hs:
        prob += pulp.lpSum(x[i] for i in idx) == 1
    else:
        prob += pulp.lpSum(x[i] for i in idx) <= 1
status = prob.solve(pulp.PULP_CBC_CMD(msg=0, threads=2, timeLimit=3000))
print('ILP status:', pulp.LpStatus[status], 'clusters used:', sum(int(v.value() or 0) for v in x))
used = Counter()
for i, v in enumerate(x):
    if (v.value() or 0) > 0.5:
        used[tuple(sorted(u[0] for u in clusters[cl_list[i]]))] += 1
print('plan types used:', used)
