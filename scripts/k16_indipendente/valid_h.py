# Check the hyperplane reduction at small n: for a line abar and class i, a zero w of the 5^12 transform
# (fft25h, mod p) must correspond exactly to: on H_i = {abar.S = i mod 5}, the digit ((abar+5u).S - i)/5 mod 5
# is uniform, with u = w placed on the 12 coordinates (u_{k*} = 0). Non-zeros must give non-uniform digits.
import os, random, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from ref import partitions, stats
n = int(sys.argv[1]); ab = list(map(int, sys.argv[2])); i = int(sys.argv[3]); ks = int(sys.argv[4])
PIV = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]; idx = [k for k in PIV if k != ks]
out = subprocess.run([D + '/enum', 'fft25h', str(n), '4294966651', '3', '12', '1'] + list(map(str, idx + ab + [i])),
                     capture_output=True, text=True, env=dict(os.environ, K16_MAXZ='100000000')).stdout
Z = {tuple(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith('zero')}
SS = [S for S in (stats(l) for l in partitions(n)) if sum(x * y for x, y in zip(ab, S)) % 5 == i]
def uniform(w):
    a = list(ab)
    for wk, k in zip(w, idx): a[k] += 5 * wk
    c = [0] * 5
    for S in SS: c[((sum(x * y for x, y in zip(a, S)) - i) % 25) // 5] += 1
    return len(set(c)) == 1
random.seed(1)
zs = random.sample(sorted(Z), min(300, len(Z)))
nz = []
while len(nz) < 300:
    w = tuple(random.randrange(5) for _ in range(12))
    if w not in Z: nz.append(w)
okz = sum(uniform(w) for w in zs); oknz = sum(not uniform(w) for w in nz)
print(f'n={n} abar={sys.argv[2]} class {i} k*={ks}: |H_i|={len(SS)} zeros mod p={len(Z)}; sampled zeros exactly uniform {okz}/{len(zs)}; sampled non-zeros exactly non-uniform {oknz}/{len(nz)}')
