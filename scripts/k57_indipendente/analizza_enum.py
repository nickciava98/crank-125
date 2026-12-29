"""Analyse histograms from enum.c: uniformity of S_b for all b in (Z/5)^5, joint (crank, S_b)."""
import itertools, sys
D = sys.argv[1]
LIST = ["01123","01134","01223","01224","01244","01334","02334","02344",
        "11224","11233","11244","11344","12233","13344","22334","22344"]
LIST = set(tuple(int(c) for c in s) for s in LIST)
keys = list(itertools.product(range(5), repeat=5))  # key order matches C (r=0 most significant)
for n in (24, 49, 74):
    lines = open(f"{D}/hist_{n}.txt").read().split()
    head, h = lines[:4], list(map(int, lines[4:]))
    tot = int(head[1])
    good, goodms, joint_ok, joint_bad = [], set(), 0, []
    for b in keys:
        S = [0]*5; J = [[0]*5 for _ in range(5)]
        for ki, q in enumerate(keys):
            s = sum(bb*qq for bb, qq in zip(b, q)) % 5
            for c in range(5):
                v = h[ki*5+c]; S[s] += v; J[c][s] += v
        if len(set(S)) == 1:
            good.append(b); goodms.add(tuple(sorted(b)))
            if all(J[c][s]*25 == tot for c in range(5) for s in range(5)): joint_ok += 1
            else: joint_bad.append(b)
    print(f"n={n} p(n)={tot} p(n)%25={tot%25} bad_size={head[2]} bad_crank_core={head[3]}")
    print(f"  good b: {len(good)}  multisets: {len(goodms)}  == list: {goodms==LIST}  extra={sorted(goodms-LIST)} missing={sorted(LIST-goodms)}")
    print(f"  joint (c,S_b) uniform for {joint_ok}/{len(good)} good b; failures {joint_bad[:5]}")
    # crank alone
    C = [sum(h[ki*5+c] for ki in range(3125)) for c in range(5)]
    print("  crank distribution:", C)
