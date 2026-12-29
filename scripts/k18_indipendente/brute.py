"""Brute force over the words of E_n, independent of fast.c (no gauge, no histogram)."""
import itertools
import random
import subprocess
import sys
import numpy as np

HERE = sys.path[0]


def words(n):
    if n == 0:
        return [()]
    out = [w + (1,) for w in words(n - 1)]
    if n >= 2:
        out += [w + (2,) for w in words(n - 2)]
    return out


def is_ordered(w):
    i = 0
    while i < len(w) and w[i] == 1:
        i += 1
    ts = []
    while i < len(w):
        assert w[i] == 2
        j = i + 1
        while j < len(w) and w[j] == 1:
            j += 1
        ts.append(j - i - 1)
        i = j
    return all(ts[k] <= ts[k + 1] for k in range(len(ts) - 1))


def E(n):
    return [w for w in words(n) if not is_ordered(w)]


def features(s, d, ws):
    """per word: counts of each edge (q,x) and end state."""
    C = np.zeros((len(ws), 2 * s), dtype=np.int64)
    end = np.zeros(len(ws), dtype=np.int64)
    for i, w in enumerate(ws):
        q = 0
        for x in w:
            C[i, 2 * q + (x - 1)] += 1
            q = d[q][x - 1]
        end[i] = q
    return C, end


def dist(s, d, a, f, C, end):
    st = (C @ np.array(a) + np.array(f)[end]) % 5
    return np.bincount(st, minlength=5)


def count_all(s, d, ws):
    C, end = features(s, d, ws)
    tot = 0
    A = np.array(list(itertools.product(range(5), repeat=2 * s)))  # 5^(2s) x 2s
    base = (C @ A.T) % 5  # words x |A|
    for f in itertools.product(range(5), repeat=s):
        st = (base + np.array(f)[end][:, None]) % 5
        cnt = np.stack([(st == j).sum(0) for j in range(5)])
        tot += int(np.all(cnt == cnt[0], axis=0).sum())
    return tot


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "b":
        n = int(sys.argv[2])
        ws = E(n)
        print("n", n, "|E_n|", len(ws))
        total = 0
        for code in itertools.product(range(2), repeat=4):
            d = [[code[0], code[1]], [code[2], code[3]]]
            c = count_all(2, d, ws)
            total += c
            print("table d01 d02 d11 d12 =", *code, "N =", c)
        print("N_total", total)
    elif mode == "s3":
        n = int(sys.argv[2])
        ws = E(n)
        total = 0
        for code in itertools.product(range(3), repeat=6):
            d = [[code[0], code[1]], [code[2], code[3]], [code[4], code[5]]]
            total += count_all(3, d, ws)
        print("s3 n", n, "N_total", total)
    elif mode == "dist":
        n, K, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        rnd = random.Random(seed)
        ws = E(n)
        bad = 0
        for k in range(K):
            s = rnd.randint(1, 5)
            d = [[rnd.randrange(s), rnd.randrange(s)] for _ in range(s)]
            a = [rnd.randrange(5) for _ in range(2 * s)]
            f = [rnd.randrange(5) for _ in range(s)]
            C, end = features(s, d, ws)
            bd = list(dist(s, d, a, f, C, end))
            args = [HERE + "/fast", "dist", str(s), str(n)] + [str(x) for r in d for x in r] + [str(x) for x in a] + [str(x) for x in f]
            out = subprocess.run(args, capture_output=True, text=True).stdout.split()
            fd = [int(x) for x in out[1:]]
            if fd != bd:
                bad += 1
                print("MISMATCH", s, d, a, f, bd, fd)
        print("dist n", n, "K", K, "seed", seed, "mismatches", bad)
