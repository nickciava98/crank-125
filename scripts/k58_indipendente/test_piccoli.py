import sys, random
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from verifica import *
random.seed(1)
def parse(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or not line.strip(): continue
        parts = [eval(x) for x in line.split('|')]
        rows.append(parts)
    return rows
ok = True
for (n, t, use_file) in [(30, 7, True), (24, 5, False), (26, 5, False), (33, 7, False)]:
    rows = []
    if use_file:
        for pr in parse(D + '/campioni_esclusi.txt')[:6] + parse(D + '/campioni_superstiti.txt')[:3]:
            rows.append(((0,) + pr[0], (0,) + pr[2], pr[1], pr[3]))
    for _ in range(5):
        rows.append(((0,) + tuple(random.randrange(t) for _ in range(t - 1)), (0,) + tuple(random.randrange(t) for _ in range(t - 1)),
                     tuple(random.randrange(t) for _ in range(t)), tuple(random.randrange(t) for _ in range(t))))
    dr = direct(n, t, rows)
    pn = partition_numbers(n)
    A = core_tables(n, t, [full(t, *r)[0] for r in rows])
    for i, (r, (N, L, Q)) in enumerate(zip(rows, dr)):
        a, b = full(t, *r)
        Nc = counts(n, t, A[i], b, pn)
        L2, Q2 = LQ(Nc, t)
        good = Nc == N and L2 == L and Q2 == Q and sum(Nc) == pn[n]
        ok &= good
    print(n, t, 'p(n)=', pn[n], 'rows', len(rows), 'all match' if ok else 'MISMATCH')
print('OK' if ok else 'FAIL')
