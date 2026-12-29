"""Finite argument for claim 4 (every cell valid for every n = 5k+4 >= 19).

The word is read from right to left.  A configuration is
  (phase, c5, open, cnt, members)
phase  : 0 = before R (suffix), 1 = between R and L, 2 = after L (prefix)
c5     : cells consumed mod 5 (cells counted from the right end)
open   : True iff the last multiple of 5 crossed was landed on (a cut)
cnt    : cells consumed, saturated at CAP
members: quotient of the member states (see member_* functions and canon)
Single-member state: (i, S, c, v)  or DEAD
  i : number of parts of mu emitted so far, mod 5
  S : sum of p(mu_i - i) so far, mod 5
  c : current run of 1s: exact if < 5, else 5 + (run mod 5)
  v : min(last completed t, 4) (4 initially: no constraint)
DEAD: the member is already outside Lambda (its K is irrelevant to V_C).
"""
import sys
from collections import Counter, deque
from common import p, FILL

DEAD = (9, 9, 9, 9)
START = (0, 0, 0, 4)


def run_inc(c):
    return c + 1 if c < 9 else 5


def run_mod(c):
    return c % 5


def member_step(st, x):
    if st == DEAD:
        return DEAD
    i, S, c, v = st
    if x == 1:
        return (i, S, run_inc(c), v)
    t_mod = run_mod(c)
    t_cap = min(c, 4)
    if v < 4 and t_cap > v:
        return DEAD
    i2 = (i + 1) % 5
    return (i2, (S + p(t_mod + 2 - i2)) % 5, 0, t_cap)


def member_final(st):
    """K mod 5 of the finished word (the pending run is the leading a ones)."""
    i, S, c, v = st
    a = run_mod(c)
    tot = S
    for j in range(1, a + 1):
        tot += p(1 - (i + j))
    ell = (i + a) % 5
    tot -= sum(p(q) for q in range(ell))
    return tot % 5


def apply_fill(st, f):
    for x in reversed(f):
        st = member_step(st, x)
    return st


def canon(members):
    """Exact quotient: multiset of members, up to a common translation of S."""
    best = None
    for d in range(5):
        tr = tuple(sorted((m if m == DEAD else (m[0], (m[1] + d) % 5, m[2], m[3])) for m in members))
        if best is None or tr < best:
            best = tr
    return best


def valid(members, m):
    V = Counter(member_final(s) for s in members if s != DEAD)
    return all(c <= m for c in V.values())


def step_struct(phase, c5, op, cnt, x, cap):
    """Advance structure by one letter; return None if the template is rejected."""
    new = c5 + x
    if new >= 5:
        new -= 5
        crossed_landed = new == 0
        op2 = crossed_landed
    else:
        op2 = op
    if new == 0:
        op2 = True
    if new == 4 and op2 and phase in (0, 2):
        return None  # a free block outside G in suffix / prefix
    return new, op2, min(cnt + x, cap)


def successors(state, cap):
    phase, c5, op, cnt, mem = state
    for x in (1, 2):
        r = step_struct(phase, c5, op, cnt, x, cap)
        if r is None:
            continue
        c5n, opn, cntn = r
        yield (phase, c5n, opn, cntn, canon([member_step(s, x) for s in mem])), x
    if c5 == 0 and op and phase in (0, 1):
        cntn = min(cnt + 4, cap)
        if phase == 0:
            mem5 = [apply_fill(mem[0], f) for f in FILL]
            yield (1, 4, False, cntn, canon(mem5)), "XR"
            yield (2, 4, False, cntn, ("m1",) + canon(mem5)), "XRsingle"
        else:
            mem25 = [apply_fill(s, f) for s in mem for f in FILL]
            yield (2, 4, False, cntn, ("m5",) + canon(mem25)), "XL"


def is_end(state):
    phase, c5, op, cnt, mem = state
    return phase == 2 and c5 == 4


def mem_of(state):
    mem = state[4]
    return (mem[1:], 1) if mem[0] == "m1" else (mem[1:], 5)


def successors_wrapped(state, cap):
    # phase-2 members carry a leading tag with m; strip/restore it
    phase = state[0]
    if phase == 2:
        tag = state[4][0]
        inner = (state[0], state[1], state[2], state[3], state[4][1:])
        for (ph, c5, op, cnt, mem), x in successors(inner, cap):
            yield (ph, c5, op, cnt, (tag,) + mem), x
    else:
        yield from successors(state, cap)


INIT = (0, 0, True, 0, (START,))


def explore(cap, min_n):
    seen = {INIT}
    dq = deque([INIT])
    bad = []
    while dq:
        st = dq.popleft()
        if is_end(st) and st[3] >= min_n:
            mem, m = mem_of(st)
            if not valid(mem, m):
                bad.append(st)
        for nxt, _ in successors_wrapped(st, cap):
            if nxt not in seen:
                seen.add(nxt)
                dq.append(nxt)
    return seen, bad


def count_by_n(nmax):
    """Exact counter (cap > nmax): number of cells and invalid cells ending at each n."""
    cap = nmax + 1
    layer = Counter({INIT: 1})
    cells, invalid = Counter(), Counter()
    by_cnt = {0: layer}
    pending = Counter({INIT: 1})
    # states graded by cnt; process in increasing cnt
    buckets = {0: Counter({INIT: 1})}
    for c in range(0, nmax + 1):
        cur = buckets.pop(c, Counter())
        for st, mult in cur.items():
            if is_end(st):
                mem, m = mem_of(st)
                cells[c] += mult
                if not valid(mem, m):
                    invalid[c] += mult
            for nxt, _ in successors_wrapped(st, cap):
                if nxt[3] <= nmax:
                    buckets.setdefault(nxt[3], Counter())[nxt] += mult
    return cells, invalid


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prove":
        seen, bad = explore(cap=19, min_n=19)
        print("reachable states:", len(seen))
        print("end states (n>=19):", sum(1 for s in seen if is_end(s) and s[3] >= 19))
        print("invalid end states (n>=19):", len(bad))
        seen0, bad0 = explore(cap=19, min_n=0)
        print("control, all n: invalid end states:", len(bad0),
              "with cnt", sorted(Counter(s[3] for s in bad0).items()))
    elif mode == "count":
        nmax = int(sys.argv[2])
        cells, invalid = count_by_n(nmax)
        for n in sorted(cells):
            print(n, "cells", cells[n], "invalid", invalid[n])
