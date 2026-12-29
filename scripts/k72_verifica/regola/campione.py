#!/usr/bin/env python3
"""Uniform random partitions of n (exact counting sampler); writes one per line.
Usage: campione.py n COUNT SEED OUT.txt"""
import random
import sys

from crank125_new import pcount_table


def main(n, count, seed, out):
    P = pcount_table(n)
    rnd = random.Random(seed)
    with open(out, "w") as f:
        for _ in range(count):
            rem, maxp, parts = n, n, []
            while rem:
                x = rnd.randrange(P[rem][min(maxp, rem)])
                for a in range(min(maxp, rem), 0, -1):
                    c = P[rem - a][a]
                    if x < c:
                        break
                    x -= c
                parts.append(a)
                rem -= a
                maxp = a
            f.write(" ".join(map(str, parts)) + "\n")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
