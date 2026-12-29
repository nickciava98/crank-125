# Validate fft25h values against a direct Python evaluation mod p at small n.
import os, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from ref import partitions, stats
P, G = 4294966651, 3
n = int(sys.argv[1]); lines = []
for spec in sys.argv[2:]:
    idx, r, i = spec.split(':'); lines.append((list(map(int, idx.split(','))), list(map(int, r.split(','))), int(i)))
SS = [stats(l) for l in partitions(n)]
w5 = pow(G, (P - 1) // 5, P)
args = [D + '/enum', 'fft25h', str(n), str(P), str(G), str(len(lines[0][0])), str(len(lines))]
for idx, r, i in lines: args += list(map(str, idx)) + list(map(str, r)) + [str(i)]
out = subprocess.run(args, capture_output=True, text=True, env=dict(os.environ, K16_ALL='1')).stdout.splitlines()
blocks = []; 
for l in out:
    if l.startswith('line'): blocks.append({})
    elif l.startswith('val '): blocks[-1][int(l.split()[1])] = int(l.split()[2])
for (idx, r, i), cv in zip(lines, blocks):
    bad = 0; dd = len(idx)
    for c in range(5 ** dd):
        w = [(c // 5 ** k) % 5 for k in range(dd)]
        v = 0
        for S in SS:
            s = sum(x * y for x, y in zip(r, S))
            if s % 5 != i: continue
            v += pow(w5, ((s - i) % 25) // 5 + sum(wk * (S[j] % 5) for wk, j in zip(w, idx)), P)
        if v % P != cv[c]: bad += 1
    print('n', n, 'idx', idx, 'r', r, 'i', i, 'values', len(cv), 'mismatches', bad)
