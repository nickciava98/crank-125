import sys, itertools, random
sys.argv = ['x', sys.argv[1], '0,0,0', '/dev/null', 'core'] + sys.argv[2:]
src = open('check_p15.py').read().split('def equi')[0]
exec(src)
def equi25(a):
    h = [0]*25
    for x in X: h[sum(u*v for u, v in zip(a, x)) % 25] += 1
    return len(set(h)) == 1
for f in sys.argv[5:]:
    Z = {tuple(map(int, s.split(','))) for s in open(f)}
    L = list(map(int, f[4:-4].split(',')))
    bad = sum(1 for a in Z if not equi25(a))
    j0 = next(i for i, x in enumerate(L) if x)
    # exhaustive slice: b nonzero only on 6 coordinates other than j0
    free = [k for k in range(15) if k != j0][:6]; ex = 0; mism = 0
    for v in itertools.product(range(5), repeat=6):
        b = [0]*15
        for k, x in zip(free, v): b[k] = x
        a = tuple((L[k] + 5*b[k]) % 25 for k in range(15))
        e = equi25(a); ex += e; mism += e != (a in Z)
    print(f, "listed", len(Z), "bad", bad, "| slice 5^6: equidistributed", ex, "mismatches", mism)
