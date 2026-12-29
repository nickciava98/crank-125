import random
from m125 import *
rng = random.Random(1)
for t in range(300):
    l = rand_partition(124, rng)
    case = case_of(l)
    if case not in GENS:
        continue
    for gi, f in enumerate(GENS[case]):
        x = f(l)
        if sum(x) != 124 or case_of(x) != case:
            c, D, q = dec(l)
            c2, D2, q2 = dec(x)
            print(case, gi, sum(x), case_of(x), 'c', c, c2, 'D', D, D2, "m'", mprime(q), mprime(q2))
            print('  sizes D', [vsize(d) for d in D], [vsize(d) for d in D2], 'q', q, q2)
            raise SystemExit
print('nessun errore')
