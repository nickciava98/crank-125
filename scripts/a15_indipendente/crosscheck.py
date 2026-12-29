"""Cross-check the automaton against brute force for n <= NMAX (all n, not only 5k+4 for the word part).

1. member automaton: K and Lambda of every word of W_n, n <= NMAX, vs the definitions;
2. per n = 5k+4 <= NMAX: histogram of cell signatures (m, |C cap Lambda|, sorted residue counts of V_C)
   computed by the automaton (exact counter) vs brute force over the cells.
"""
import sys
from collections import Counter, defaultdict
from common import words, K, in_lambda, cell_template
import automaton as A


def sig(Kvals, m):
    c = Counter(Kvals)
    return (m, len(Kvals), tuple(sorted((c[r] for r in range(5)), reverse=True)))


def brute_sigs(n):
    cells = defaultdict(list)
    for w in words(n):
        templ, key, m = cell_template(w, n)
        cells[templ].append((w, m))
    h = Counter()
    for mem in cells.values():
        m = mem[0][1]
        h[sig([K(w) for w, _ in mem if in_lambda(w)], m)] += 1
    return h


def auto_sigs(nmax):
    cap = nmax + 1
    buckets = {0: Counter({A.INIT: 1})}
    out = defaultdict(Counter)
    for c in range(nmax + 1):
        for st, mult in buckets.pop(c, Counter()).items():
            if A.is_end(st):
                mem, m = A.mem_of(st)
                out[c][sig([A.member_final(s) for s in mem if s != A.DEAD], m)] += mult
            for nxt, _ in A.successors_wrapped(st, cap):
                if nxt[3] <= nmax:
                    buckets.setdefault(nxt[3], Counter())[nxt] += mult
    return out


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    bad = 0
    tot = 0
    for n in range(1, nmax + 1):
        for w in words(n):
            st = A.START
            for x in reversed(w):
                st = A.member_step(st, x)
            lam = st != A.DEAD
            tot += 1
            if lam != in_lambda(w) or (lam and A.member_final(st) != K(w)):
                bad += 1
    print(f"member automaton: {tot} words n=1..{nmax}, mismatches {bad}")
    a = auto_sigs(nmax)
    for n in range(4, nmax + 1, 5):
        b = brute_sigs(n)
        print(f"n={n}: cells {sum(b.values())}, signature classes {len(b)}, automaton==brute: {a[n] == b}")
