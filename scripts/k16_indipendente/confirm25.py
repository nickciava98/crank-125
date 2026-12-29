# Re-examine (b) lines whose class-0 transform had a zero mod p1: second prime, then exact count mod 25.
import itertools, os, re, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__))
P1, P2, G = 4294966651, 4294966001, 3
ENV = dict(os.environ, OMP_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', K16_MAXZ='100000000')
n = int(sys.argv[1]); logf = sys.argv[2]
PIV = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]
R = [[0,0,0,0,0,0,0,0,1,2,1,3,1,0,0], [0,0,0,0,0,0,0,0,3,1,2,2,0,1,0]]
Rspan = [tuple((a * x + b * y) % 5 for x, y in zip(*R)) for a in range(5) for b in range(5)]
cands = [(int(m.group(1)), tuple(map(int, m.group(2)))) for m in re.finditer(r'line (\d+) abar=(\d{15}) class 0: zeros mod p1 = [1-9]', open(logf).read())]
log = lambda *x: print(*x, flush=True)
def run(a): return subprocess.run([D + '/enum'] + list(map(str, a)), capture_output=True, text=True, env=ENV).stdout
for li, ab in cands:
    v = next(v for v in Rspan if all((ab[k] - v[k]) % 5 == 0 for k in (12, 13)))
    r = tuple((x - y) % 5 for x, y in zip(ab, v))
    ks = next(k for k in PIV if r[k]); idx = [k for k in PIV if k != ks]
    zs = []
    for P in (P1, P2):
        out = run(['fft25h', n, P, G, 12, 1] + idx + list(ab) + [0])
        zs.append({tuple(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith('zero')})
    log(f'line {li} abar={"".join(map(str, ab))} k*={ks}: zeros p1={len(zs[0])} p2={len(zs[1])} common={len(zs[0] & zs[1])}')
    for w in sorted(zs[0] | zs[1]):
        a = list(ab)
        for wk, k in zip(w, idx): a[k] = (a[k] + 5 * wk) % 25
        dist = list(map(int, run(['dist', n, 25] + a).split()[1:]))
        log(f'   w={w} in p1={w in zs[0]} p2={w in zs[1]} -> a={a} exact mod 25: {"EQUI" if len(set(dist)) == 1 else "NOT"} min={min(dist)} max={max(dist)}')
