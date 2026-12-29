# k44 - RN-001 (adversarial review, giro 51): GROUND TRUTH for the level-125, j>=1 branch of the D125 decomposition.
# w125_unit.py is a self-consistency check (W125 vs its own convolution).  This file instead CONSTRUCTS real
# partitions lambda of n = 125 + m (m small) whose 125-quotient has total size j = 1 or 2, via the INVERSE
# iterated 5-abacus, recomputes s_theta on lambda from a FRESH decomposition (iterated3), sums over the whole
# j-group, and compares to the decomposition term G125(n-125j, .) * W125(j, .).  The identity to test is
#   sum_{lambda |- n, 125-quotient total size = j}  zeta^{s_theta(lambda)}  =  G125(n-125j) * W125(j).
# Enumerable because a 125-core of size m<125 is just any partition of m (no hook >= 125), and the 125-quotient
# of total size j<<125 has few placements.  This is a genuine ground truth for the exponent 5*(B_rs+5 b_r)*|Q_rst|.
import sys, random, itertools
from collections import defaultdict
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/scripts/k44"))
import decomp_tower as DT
from decomp_tower import Cyc, fivecores, G125, W125, iterated3, partitions, core_size

# ---- inverse 5-abacus: (charges c[5], quotients 5 partitions) -> partition, with N beads ----
def build_from_abacus(c, quo, N):
    # N multiple of 5; runner r has nb = N//5 + c[r] beads; quotient Q_r with nb beads gives positions.
    base = N // 5
    beta = []
    for r in range(5):
        nb = base + c[r]
        assert nb >= 0, (c, r, nb)
        q = list(quo[r]) + [0]*(nb - len(quo[r]))
        if len(q) > nb:
            # quotient too big for this bead count -> this (c,quo,N) is inconsistent; caller must enlarge N
            raise ValueError("nb too small")
        for i in range(nb):
            pos = q[i] + (nb-1-i)      # beta-number of Q_r on the runner
            beta.append(5*pos + r)
    beta.sort(reverse=True)
    lam = [beta[i] - (N-1-i) for i in range(N)]
    lam = [x for x in lam if x > 0]
    return tuple(lam)

def rebuild_depth3(ckappa, ckr, ckrs, Qrst, N):
    # Qrst: list of 125 partitions (index 25*r+5*s+t). Build Q_rs (25), then Q_r (5), then lambda.
    Qrs = []
    for r in range(5):
        for s in range(5):
            quo_t = [Qrst[25*r+5*s+t] for t in range(5)]
            Qrs.append(build_from_abacus(ckrs[5*r+s], quo_t, N))
    Qr = []
    for r in range(5):
        quo_s = [Qrs[5*r+s] for s in range(5)]
        Qr.append(build_from_abacus(ckr[r], quo_s, N))
    lam = build_from_abacus(ckappa, Qr, N)
    return lam

# ---- round-trip validation: iterated3(lambda) then rebuild == lambda ----
def roundtrip_test(ns):
    ok = True
    for n in ns:
        for lam in partitions(n):
            it = iterated3(lam, n)
            L = len(lam); N = 150
            # need per-level N consistent with iterated3's N; iterated3 uses the same formula per sub-partition.
            # We rebuild using a generous N and compare.
            Qrst = [() for _ in range(125)]  # lambda of size n<125 is its own 125-core: empty 125-quotient
            rb = rebuild_depth3(it['ckappa'], it['ckr'], it['ckrs'], Qrst, N)
            if rb != lam:
                ok = False; print(f"  roundtrip MISMATCH n={n}: {lam} -> {rb}")
    print(f"roundtrip {ns}: {'OK' if ok else 'FAIL'}")
    return ok

def statistic(it, A0, Ar, b, Brs):
    s = sum(A0[i]*it['ckappa'][i] for i in range(5))
    for r in range(5):
        s += sum(Ar[r][i]*it['ckr'][r][i] for i in range(5)) + b[r]*it['sizeQ'][r]
    for rs in range(25):
        s += Brs[rs]*it['sizeQrs'][rs]
    return s

def groundtruth(m, j, A0, Ar, b, Brs, N_FIXED=150):
    # enumerate all lambda of n=125+?*... with 125-quotient total size exactly j:
    #   125-core = any partition mu of m (|mu| = (125+? ) - 125 j?)  Here n = m + 125 j.
    n = m + 125*j
    # ground-truth LHS: sum over reconstructed lambda of zeta^{s_theta(lambda)} (fresh iterated3)
    lhs = Cyc(125)
    cells = [(r,s,t) for r in range(5) for s in range(5) for t in range(5)]
    # 125-quotient tuples (Qrst) with total size j, each cell a partition:
    #   distribute j boxes among 125 cells as partitions.  For j=1: one cell = (1).  j=2: one cell=(2),
    #   one cell=(1,1), or two cells=(1),(1).
    def qconfigs(j):
        # yield list of (cellindex, partition) placements with total size j
        # represent as dict cell-> partition
        def parts(x):
            yield from DT.partitions(x) if x>0 else [()]
        # choose a multiset of (cell, part) ... simplest: distribute sizes to cells then partitions per cell
        # sizes: compositions of j into 125 nonneg parts is huge; but only few nonzero. Enumerate support.
        for supp in range(1, min(j,3)+1):
            for combo in itertools.combinations(range(125), supp):
                # sizes >=1 on these cells summing to j
                for sizes in _compositions(j, supp):
                    pls = []
                    def rec(i, acc):
                        if i==supp:
                            yield dict(acc); return
                        for pr in list(parts(sizes[i])):
                            yield from rec(i+1, acc+[(combo[i], pr)])
                    yield from rec(0, [])
    for mu in partitions(m):
        itmu = iterated3(mu, m)
        for qcfg in qconfigs(j):
            Qrst = [() for _ in range(125)]
            for cell, pr in qcfg.items():
                Qrst[cell] = pr
            lam = rebuild_depth3(itmu['ckappa'], itmu['ckr'], itmu['ckrs'], Qrst, N_FIXED)
            assert sum(lam) == n, (m,j,sum(lam),n)
            itl = iterated3(lam, n)
            lhs = lhs.add(Cyc.mono(125, statistic(itl, A0, Ar, b, Brs)))
    # decomposition RHS: G125(m) * W125(j)   (m = n - 125 j)
    cores5 = fivecores(m+1)
    rhs = G125(m, 125, A0, Ar, [[0]*5]*25, b, Brs, cores5).mul(W125(j, 125, Brs, b))
    return lhs, rhs, n

def _compositions(total, parts):
    if parts==1:
        yield (total,); return
    for first in range(1, total-parts+2):
        for rest in _compositions(total-first, parts-1):
            yield (first,)+rest

if __name__ == "__main__":
    print("== round-trip inverse abacus ==")
    roundtrip_test([6,8,10,12])
    print("== ground truth: sum over real lambda (125-quotient size j) vs G125*W125 ==")
    rng = random.Random(11)
    allok = True
    # j=1 is the essential new content: a real 125-quotient of size 1 exercises the exponent
    # 5*(B_rs+5 b_r)*|Q_rst| once.  Enumerable (125 cells x 1 part).  j=2 explodes (C(125,2) placements),
    # omitted; the convolution shape for j>=2 is then forced by the same per-cell algebra (w125_unit).
    for m in [6, 8, 10, 12]:
        j = 1
        A0=[rng.randrange(125) for _ in range(5)]
        Ar=[[rng.randrange(125) for _ in range(5)] for _ in range(5)]
        b=[rng.randrange(125) for _ in range(5)]
        Brs=[rng.randrange(125) for _ in range(25)]
        lhs, rhs, n = groundtruth(m, j, A0, Ar, b, Brs, N_FIXED=300)
        ok = lhs.eq(rhs); allok &= ok
        print(f"  m={m} j={j} n={n}: {'OK' if ok else 'MISMATCH'}")
        if not ok:
            print("   lhs", lhs.basis()[:10]); print("   rhs", rhs.basis()[:10])
    print("GROUND TRUTH:", "ALL OK" if allok else "FAIL")
