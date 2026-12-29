#!/usr/bin/env python3
"""Compare the per-cell, per-piece histogram of the real map (crank125_c stats) with pezzi.py.
Usage: controlla_pezzi.py FILE.stats PEZZI_OUT"""
import sys


def main(stats, pz):
    line = [l for l in open(pz) if l.startswith("PIECES")][0].split(None, 6)
    afree, r1tot, bnc, bctot = map(int, line[2:6])
    rest = line[6]
    r1 = eval(rest[:rest.index("]") + 1])
    bc = eval(rest[rest.index("]") + 1:])
    expect = {0: [afree // 5] * 5, 1: r1, 2: [bnc // 5] * 5, 3: bc}
    bad = 0
    for l in open(stats):
        f = l.split()
        if f[0] == "SIGMA":
            print("Sigma (5 not| w): partitions %s, g1 != 3*crank+3: %s, g2 != sum i|Q_i|: %s" % tuple(f[1:]))
            continue
        a, b, pc = map(int, f[1:4])
        h = list(map(int, f[4:9]))
        if h != expect[pc]:
            bad += 1
            print("cell", a, b, "piece", pc, h, "expected", expect[pc])
    print("cells x pieces differing from pezzi.py:", bad, "of 100")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
