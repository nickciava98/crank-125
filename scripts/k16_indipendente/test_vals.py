# Compare every transform value of C fft5/fft25 with a direct Python evaluation mod p.
import itertools, os, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from ref import partitions, stats
P, G = 4294966651, 3
n = int(sys.argv[1]); idx = list(map(int, sys.argv[2].split(','))); rt = list(map(int, sys.argv[3].split(','))) if len(sys.argv) > 3 else None
SS = [stats(l) for l in partitions(n)]
w25 = pow(G, (P - 1) // 25, P); w5 = pow(w25, 5, P)
args = [D + '/enum', 'fft25' if rt else 'fft5', str(n), str(P), str(G), str(len(idx))] + list(map(str, idx)) + (list(map(str, rt)) if rt else [])
out = subprocess.run(args, capture_output=True, text=True, env=dict(os.environ, K16_ALL='1')).stdout
cv = {int(l.split()[1]): int(l.split()[2]) for l in out.splitlines() if l.startswith('val ')}
bad = 0
for c in range(5 ** len(idx)):
    b = [(c // 5 ** k) % 5 for k in range(len(idx))]
    v = 0
    for S in SS:
        e = sum(bk * (S[i] % 5) for bk, i in zip(b, idx)) % 5
        if rt: v += pow(w25, sum(x * y for x, y in zip(rt, S)) % 25, P) * pow(w5, e, P)
        else: v += pow(w5, e, P)
    if v % P != cv[c]: bad += 1
print('n', n, 'idx', idx, 'rt', rt, 'values', len(cv), 'mismatches', bad)
