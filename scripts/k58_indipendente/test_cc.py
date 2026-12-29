import sys, random, subprocess
import numpy as np
D = sys.argv[0].rsplit('/', 1)[0]
sys.path.insert(0, D)
from cc_filtro import *
from verifica import partitions, abacus

random.seed(7)
ok = True
# ---- 1. counter vs brute force on random systems
for trial in range(400):
    d = random.randint(1, 5)
    nl = random.randint(0, 3); nq = random.randint(0, 3)
    def rq():
        A = np.random.randint(0, 7, (d, d)); A = (A + A.T) % 7
        if random.random() < 0.3:  # low rank
            v = np.random.randint(0, 7, d); A = (np.outer(v, v) * random.randint(1, 6)) % 7
        return (random.randrange(7), np.random.randint(0, 7, d), A)
    lin = [(random.randrange(7), np.random.randint(0, 7, d)) for _ in range(nl)]
    quads = [rq() for _ in range(nq)]
    if random.random() < 0.3 and nq >= 2:
        c, b, A = quads[0]; c2, b2, A2 = quads[1]
        quads.append(((c + 2 * c2) % 7, (b + 2 * b2) % 7, (A + 2 * A2) % 7))
    allp = [(c, b, np.zeros((d, d), dtype=np.int64)) for c, b in lin] + quads
    N0 = brute(allp, d)
    N1, how = count_system(lin, quads, d, brute_max=0)
    if N1 is not None and N1 != N0:
        ok = False; print('counter mismatch', N0, N1, how)
    if len(quads) == 1 and not lin:
        if count_one(quads[0], d) != N0: ok = False; print('count_one mismatch')
print('counter test', 'OK' if ok else 'FAIL')

# ---- 2. moments pipeline vs direct enumeration (t=7, n=30 and n=37; t=5 n=24)
for t, n in [(7, 30), (7, 37), (5, 24)]:
    M = t * t
    pairs = [(tuple(random.randrange(t) for _ in range(t - 1)), tuple(sorted(random.randrange(t) for _ in range(t)))) for _ in range(6)]
    inp = "%d\n" % len(pairs) + "\n".join(" ".join(map(str, a)) for a, b in pairs) + "\n"
    subprocess.run([D + '/nuclei_momenti', str(t), str(n), D + '/tmp/t.bin'], input=inp, text=True, check=True, capture_output=True)
    raw = np.fromfile(D + '/tmp/t.bin', dtype=np.uint8)
    NA = len(ca_types(t)); J = n // t
    CAs = raw.reshape(len(pairs), J + 1, M, NA)
    Q = Quotient(t, n)
    parts = [abacus(lam, t)[:2] for lam in partitions(n)]
    for (a0, b0), CA in zip(pairs, CAs):
        T0, T1, T2 = combine(t, CA, Q.table(b0))
        eqs = system(t, T0, T1, T2)
        a = (0,) + a0
        # direct
        DT0 = np.zeros(M, dtype=np.int64); DT1 = np.zeros((M, 2 * t - 1), dtype=np.int64); DT2 = np.zeros((M, 2 * t - 1, 2 * t - 1), dtype=np.int64)
        for c, m in parts:
            s0 = sum(x * y for x, y in zip(a, c)) + sum(x * y for x, y in zip(b0, m))
            w = s0 % M
            y = np.array(c[1:] + m)
            DT0[w] += 1; DT1[w] += y; DT2[w] += np.outer(y, y)
        good = (DT0 % t == T0).all() and (DT1 % t == T1).all() and (DT2 % t == T2).all()
        # evaluate L_v, Q_v at random lifts directly
        for _ in range(5):
            x = np.random.randint(0, t, 2 * t - 1)
            Ld = [0] * t; Qd = [0] * t
            for c, m in parts:
                s0 = sum(xx * yy for xx, yy in zip(a, c)) + sum(xx * yy for xx, yy in zip(b0, m))
                sp = int(x @ np.array(c[1:] + m))
                v = s0 % t; e = (s0 % M) // t
                Ld[v] = (Ld[v] + (e + sp) % t) % t; Qd[v] = (Qd[v] + ((e + sp) % t) ** 2) % t
            for v, ((l0, l), (q0, q, A)) in enumerate(eqs):
                if (l0 + l @ x) % t != Ld[v] or (q0 + q @ x + x @ A @ x) % t != Qd[v]: good = False
        if not good: ok = False
        print(t, n, a0, b0, 'match' if good else 'MISMATCH')
print('OK' if ok else 'FAIL')
