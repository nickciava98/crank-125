import sys, time, random
from multiprocessing import Pool
from common import *

N = fib_words(80)
SEED = 20261209
NW = 10**6
NPROC = 8

def rand_word(rng, s):
    out = []
    while s > 0:
        if s == 1 or rng.randrange(N[s]) < N[s - 1]:
            out.append("1"); s -= 1
        else:
            out.append("2"); s -= 2
    return "".join(out)

def Fset(w, n):
    K = (n - BL) // Z
    return free_blocks(prefix_index(w, n), K)

def work(args):
    n, idx, cnt = args
    rng = random.Random(SEED * 1000 + n * 10 + idx)
    K = (n - BL) // Z
    checks = fails = empty = cellchk = cellfail = 0
    for _ in range(cnt):
        w = rand_word(rng, n)
        pos = prefix_index(w, n)
        F = free_blocks(pos, K)
        if not F:
            empty += 1
            continue
        sk = skeleton(w, n)
        L, R = F[0], F[-1]
        for j in F:
            sub = rand_word(rng, BL)
            w2 = w[:pos[Z * j]] + sub + w[pos[Z * j + BL]:]
            checks += 1
            if Fset(w2, n) != F:
                fails += 1
            if j in (L, R):
                cellchk += 1
                if skeleton(w2, n) != sk:
                    cellfail += 1
    return checks, fails, empty, cellchk, cellfail

if __name__ == "__main__":
    for n in (49, 74):
        t0 = time.time()
        per = NW // NPROC
        with Pool(NPROC) as p:
            res = p.map(work, [(n, i, per) for i in range(NPROC)])
        tot = [sum(r[k] for r in res) for k in range(5)]
        print("(d) n=%d words=%d seed=%d checks=%d fails=%d F_empty=%d cell_checks=%d cell_fails=%d time=%.1fs"
              % (n, per * NPROC, SEED, *tot, time.time() - t0), flush=True)
