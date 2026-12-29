# Re-check every S(w125)=0 mod P1 candidate: first with primes P2, P3 (a non-zero value proves S != 0),
# survivors with the exact integer count vector mod 125 (check_v7_c.exact_counts).
import sys, subprocess
sys.path.insert(0, '.')
P2, P3 = 536865001, 536863001
cands = [list(map(int, l.split()[1:])) for l in open(sys.argv[1]) if l.startswith("ZERO125")]
def val(P, ab):
    out = subprocess.run(["./v7", str(P), "single"] + [str(x) for x in ab], capture_output=True, text=True).stdout.split()
    return int(out[5])
surv = []
for ab in cands:
    if val(P2, ab) == 0 and val(P3, ab) == 0: surv.append(ab)
print("candidates mod P1 =", len(cands), "; still zero mod P2 and P3 =", len(surv))
if surv:
    from check_v7_c import exact_counts
    for ab in surv:
        N = exact_counts(ab[:4], ab[4:])
        print("EXACT", ab, "equidistributed mod 125:", len(set(N.tolist())) == 1)
