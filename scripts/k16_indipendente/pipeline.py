# Full pipeline for claim (a) and (b) at a given n.
#   python3 pipeline.py n [--full] [--classes 0] [--batch 5]
# --full: for (b) also run all 5 classes and the direct 5^d transform per line, and compare.
import itertools, os, subprocess, sys, time
D = os.path.dirname(os.path.abspath(__file__))
P1, G1, P2, G2 = 4294966651, 3, 4294966001, 3
ENV = dict(os.environ, OMP_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', K16_MAXZ='100000000')
args = sys.argv[1:]; n = int(args[0]); full = '--full' in args
classes = [int(c) for c in args[args.index('--classes') + 1].split(',')] if '--classes' in args else [0, 1, 2, 3, 4]
batch = int(args[args.index('--batch') + 1]) if '--batch' in args else 5
only = args[args.index('--only') + 1] if '--only' in args else None   # e.g. "0-35" : line index range for (b)
def run(a):
    t = time.time(); r = subprocess.run([D + '/enum'] + list(map(str, a)), capture_output=True, text=True, env=ENV)
    return r.stdout, time.time() - t
def zeros_blocks(out):
    blocks, cur = [], None
    for l in out.splitlines():
        if l.startswith('line'): cur = set(); blocks.append(cur)
        elif l.startswith('value_at_0') and cur is None: cur = set(); blocks.append(cur)
        elif l.startswith('zero'): cur.add(tuple(map(int, l.split()[1:])))
    return blocks
def dist(a, m):
    out, _ = run(['dist', n, m] + list(a)); return list(map(int, out.split()[1:]))
log = lambda *x: print(*x, flush=True)
# 1. affine span mod 5
out, t = run(['span', n]); L = out.splitlines()
v0 = list(map(int, L[0].split()[1:])); basis = [list(map(int, l.split()[1:])) for l in L if l.startswith('b ')]
piv = sorted(next(k for k in range(15) if b[k]) for b in basis); d = len(basis)
free = [k for k in range(15) if k not in piv]
R = []
for f in free:
    u = [0] * 15; u[f] = 1
    for b in basis:
        p = next(k for k in range(15) if b[k]); u[p] = (-sum(b[k] * u[k] for k in free)) % 5
    R.append(u)
for u in R: assert all(sum(x * y for x, y in zip(u, b)) % 5 == 0 for b in basis)
log(f'n={n} span: d={d} pivots={piv} relations(u, const)=' + str([(u, sum(x * y for x, y in zip(u, v0)) % 5) for u in R]) + f' [{t:.0f}s]')
# 2. mod 5
zs = []
for P, G in [(P1, G1), (P2, G2)]:
    out, t = run(['fft5', n, P, G, d] + piv); zs.append(zeros_blocks(out)[0]); log(f'fft5 p={P}: {len(zs[-1])} zeros [{t:.0f}s]')
cand = sorted(zs[0] | zs[1])
eq = []
for b in cand:
    a = [0] * 15
    for k, i in enumerate(piv): a[i] = b[k]
    dd = dist(a, 5)
    ok = len(set(dd)) == 1
    if ok: eq.append(tuple(a))
    if not (b in zs[0] and b in zs[1]) or not ok: log('  candidate', a, 'in p1' if b in zs[0] else '', 'in p2' if b in zs[1] else '', dd, 'EQUI' if ok else 'NOT (false zero mod p)')
reps = sorted({a for a in eq if a[next(k for k in range(15) if a[k])] == 1})
Rspan = sorted({tuple(sum(c * u[k] for c, u in zip(cs, R)) % 5 for k in range(15)) for cs in itertools.product(range(5), repeat=len(R))})
log(f'(a) exact-confirmed pivot-supported vectors: {len(eq)}; lines in quotient: {len(reps)}; |R|={len(Rspan)}; vectors in F5^15: {len(eq) * len(Rspan)}; lines: {len(eq) * len(Rspan) // 4}')
for r in reps: log('  quotient line rep', r)
# 3. mod 25 on each of the lines: abar = r + v, lift entries 0..4
lines = [(r, tuple((x + y) % 5 for x, y in zip(r, v))) for r in reps for v in Rspan]
if only: lo, hi = map(int, only.split('-')); sel = list(range(lo, min(hi, len(lines))))
else: sel = list(range(len(lines)))
log(f'(b) {len(lines)} lines, processing {len(sel)} (classes {classes}, batch {batch})')
found = []
for i in classes:
    for s in range(0, len(sel), batch):
        chunk = sel[s:s + batch]; a = ['fft25h', n, P1, G1, d - 1, len(chunk)]
        for li in chunk:
            r, ab = lines[li]; ks = next(k for k in piv if r[k]); a += [k for k in piv if k != ks] + list(ab) + [i]
        out, t = run(a); bl = zeros_blocks(out)
        for li, z in zip(chunk, bl):
            lines_z = lines[li] + (z,)
            if z: found.append((li, i, z))
            log(f'  line {li} abar={"".join(map(str, lines[li][1]))} class {i}: zeros mod p1 = {len(z)}')
        log(f'  batch done [{t:.0f}s]')
    if not full: break
log(f'(b) lines with candidate zeros (class {classes[0]} mod p1): {sorted(set(f[0] for f in found if f[1] == classes[0]))}')
if full:
    tot_h = 0
    for li in sel:
        zi = [f[2] for f in found if f[0] == li]
        inter = set.intersection(*zi) if len(zi) == len(classes) else set()
        out, t = run(['fft25', n, P1, G1, d] + piv + list(lines[li][1]))
        zd = zeros_blocks(out)[0]
        log(f'  line {li}: hyperplane intersection {len(inter)} (x5 = {5 * len(inter)}) vs direct {len(zd)} ' + ('AGREE' if 5 * len(inter) == len(zd) else 'DISAGREE'))
        for u in list(zd)[:3]:
            a = list(lines[li][1])
            for k, ii in enumerate(piv): a[ii] = (a[ii] + 5 * u[k]) % 25
            log('     direct zero -> exact dist mod 25:', a, dist(a, 25))
