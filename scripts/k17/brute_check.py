# Brute force check of `auto eval`: sum over E_n of g^stat mod P1, stat = a.N + f(end), random tables.
import random, subprocess, sys, os
REV = bool(os.environ.get('K17_REV'))
BIN = os.environ.get('K17_BIN', './auto')
P, g = 2147482921, 870035514
def words(m):
    if m == 0: yield (); return
    for x in (1, 2):
        if x <= m:
            for w in words(m - x): yield (x,) + w
def ordered(w):
    i = 0
    while i < len(w) and w[i] == 1: i += 1
    tl = []
    for x in w[i:]:
        if x == 2: tl.append(0)
        else: tl[-1] += 1
    return all(tl[j] <= tl[j+1] for j in range(len(tl) - 1))
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
bad = 0; tests = 0
for n in (9, 14, 19):
    W = [w for w in words(n) if not ordered(w)]
    for _ in range(40):
        s = random.randint(1, 6)
        dl = [random.randrange(s) for _ in range(2*s)]
        a = [random.randrange(5) for _ in range(2*s)]; f = [random.randrange(5) for _ in range(s)]
        tot = 0
        for w in W:
            q = 0; st = 0
            for x in (reversed(w) if REV else w): st += a[2*q + x - 1]; q = dl[2*q + x - 1]
            st += f[q]; tot += pow(g, st % 5, P)
        tot %= P
        out = int(subprocess.check_output([BIN, "eval", str(n), str(s)] + list(map(str, dl + a + f))))
        tests += 1; bad += (out != tot)
print("brute_check" + (" rev" if REV else "") + ": tests", tests, "mismatches", bad, "(n = 9, 14, 19; s = 1..6; |E_19| =", len(W), ")")
