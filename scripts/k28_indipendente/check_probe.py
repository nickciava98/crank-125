import sys
sys.path.insert(0, sys.path[0])
from ref import S, partitions
Q = 65521
e = (Q - 1) // 5
z = next(pow(g, e, Q) for g in range(2, 100) if pow(g, e, Q) != 1)  # same choice as C
rel = [l for l in open('rel24.txt').read().split('\n') if l.strip()]
keep = list(map(int, rel[0].split()))[1:]; KD = len(keep)
A0 = [list(map(int, l.split())) for l in open('a0s24.txt') if l.strip()]
vecs = [S(l) for l in partitions(24)]
bad = tot = 0
for line in open('probe_out.txt'):
    b, u, val = map(int, line.split())
    w = [(u // 5 ** j) % 5 for j in range(KD)]
    acc = 0
    for v in vecs:
        t = (sum(a * x for a, x in zip(A0[b], v)) % 25) // 5
        e2 = (t + sum(wj * (v[k] % 5) for wj, k in zip(w, keep))) % 5
        acc = (acc + pow(z, e2, Q)) % Q
    tot += 1; bad += acc != val
print("probe values checked", tot, "mismatches", bad)
# reduced a0' check against printed a0red
dl = [list(map(int, l.split())) for l in rel[1:]]
for line in open('lift24b.txt'):
    a0 = list(map(int, line.split('|')[0].split()[1:])); red = line.split('a0red ')[1].split()[0]
    ap = [a0[k] for k in keep]
    for d in dl:
        for i, k in enumerate(keep): ap[i] = (ap[i] + a0[d[0]] * d[2 + k]) % 5
    assert ''.join(map(str, ap)) == red, (a0, red)
print("a0red ok")
