# Exact integer confirmation of mod-5 candidates: counts of a.S mod 5 over all of P_99.
import subprocess, os
D = os.path.dirname(os.path.abspath(__file__))
PIV = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]
def cands(f): return set(tuple(map(int, l.split()[1:])) for l in open(os.path.join(D, f)) if l.startswith('zero'))
c1, c2 = cands('fft5_p1.txt'), cands('fft5_p2.txt')
allc = sorted(c1 | c2)
R = [[0,0,0,0,0,0,0,0,1,2,1,3,1,0,0], [0,0,0,0,0,0,0,0,3,1,2,2,0,1,0]]
def dist(a, m=5):
    out = subprocess.run([D + '/enum', 'dist', '99', str(m)] + list(map(str, a)), capture_output=True, text=True).stdout
    return list(map(int, out.split()[1:]))
res = []
for b in allc:
    a = [0] * 15
    for k, i in enumerate(PIV): a[i] = b[k]
    d = dist(a)
    res.append((b, a, d, len(set(d)) == 1, b in c1, b in c2))
    print('cand', ' '.join(map(str, a)), 'p1' if b in c1 else '--', 'p2' if b in c2 else '--', 'dist', d, 'EQUI' if len(set(d)) == 1 else 'NOT', flush=True)
# spot-check coset logic: a + v for v in R-span
eq = [r for r in res if r[3]]
for r in eq[:3]:
    for al, be in [(1, 0), (0, 1), (2, 3)]:
        a2 = [(x + al * y + be * z) % 5 for x, y, z in zip(r[1], *R)]
        d = dist(a2)
        print('coset', ' '.join(map(str, a2)), 'dist', d, 'EQUI' if len(set(d)) == 1 else 'NOT', flush=True)
print('confirmed_in_pivot_space', len(eq), 'lines_in_quotient', len(eq) // 4, 'vectors_in_F5^15', len(eq) * 25, 'lines_in_F5^15', len(eq) * 25 // 4)
