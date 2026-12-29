# Validate C fft5/fft25 at small n against brute force over Python reference statistics.
import itertools, subprocess, sys
D = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/scripts/k16_indipendente')
sys.path.insert(0, D)
from ref import partitions, stats
P, G = '4294966651', '3'
n = int(sys.argv[1]); idx = list(map(int, sys.argv[2].split(','))); rt = list(map(int, sys.argv[3].split(','))) if len(sys.argv) > 3 else None
SS = [stats(l) for l in partitions(n)]
def zeros_c(mode, extra=[]):
    out = subprocess.run([D + '/enum', mode, str(n), P, G, str(len(idx))] + list(map(str, idx)) + extra, capture_output=True, text=True).stdout
    return set(tuple(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith('zero'))
def brute(mod, base):
    z = set()
    for b in itertools.product(range(5), repeat=len(idx)):
        a = list(base); 
        for k, i in enumerate(idx): a[i] = (a[i] + (5 if mod == 25 else 1) * b[k]) % mod
        cnt = [0] * mod
        for S in SS: cnt[sum(x * y for x, y in zip(a, S)) % mod] += 1
        if len(set(cnt)) == 1: z.add(b)
    return z
if rt is None:
    zc, zb = zeros_c('fft5'), brute(5, [0] * 15)
else:
    zc, zb = zeros_c('fft25', list(map(str, rt))), brute(25, rt)
print('n', n, 'idx', idx, 'rt', rt, 'fft zeros', len(zc), 'brute', len(zb), 'EQUAL' if zc == zb else 'DIFFERENT')
