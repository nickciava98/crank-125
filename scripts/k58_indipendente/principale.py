import sys, random, json
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from verifica import *
def parse(path):
    return [[eval(x) for x in line.split('|')] for line in open(path) if line.strip() and not line.startswith('#')]
out = {}
# ---- (4) t=5 n=124
t, n = 5, 124
pn = partition_numbers(n)
print('p(124)=', pn[n], 'mod125=', pn[n] % 125)
cases = [((20, 20, 0, 10), (5, 8, 14, 14, 22)), ((5, 15, 5, 0), (1, 11, 17, 23, 23)),
         ((10, 10, 0, 5), (7, 10, 17, 18, 21)), ((15, 20, 15, 0), (2, 7, 14, 16, 16))]
random.seed(2026)
rows4 = []
for a, b in cases:
    a = (0,) + a
    rows4.append(('dato', a, b))
for a, b in cases:
    a = (0,) + a
    a0 = [x % 5 for x in a]; b0 = [x % 5 for x in b]
    al = [0] + [random.randrange(5) for _ in range(4)]; be = [random.randrange(5) for _ in range(5)]
    A_, B_ = full(5, a0, al, b0, be)
    rows4.append(('sollevamento', tuple(A_), tuple(B_)))
A = core_tables(n, t, [r[1] for r in rows4])
for i, (kind, a, b) in enumerate(rows4):
    N = counts(n, t, A[i], list(b), pn)
    assert sum(N) == pn[n]
    L, Q = LQ(N, t)
    print('(4)', kind, 'a=', a, 'b=', b, 'uniform=', len(set(N)) == 1, 'L=', L, 'Q=', Q,
          'Nmod5 all0=', all(x % 5 == 0 for x in N), 'N=', N if len(set(N)) > 1 else N[0])
sys.stdout.flush()
# ---- (2)(3) t=7 n=2301
t, n = 7, 2301
pn = partition_numbers(n)
print('p(2301)=', pn[n], 'mod 343=', pn[n] % 343, 'mod 2401=', pn[n] % 2401, '24n mod 2401=', 24 * n % 2401)
ex = parse(D + '/campioni_esclusi.txt'); su = parse(D + '/campioni_superstiti.txt')
rows = []
for pr in ex: rows.append(('E', (0,) + pr[0], (0,) + pr[2], pr[1], pr[3], pr[4], pr[5]))
for pr in su: rows.append(('S', (0,) + pr[0], (0,) + pr[2], pr[1], pr[3], None, None))
A = core_tables(n, t, [full(7, r[1], r[2], r[3], r[4])[0] for r in rows])
res = []
for i, r in enumerate(rows):
    a, b = full(7, r[1], r[2], r[3], r[4])
    N = counts(n, t, A[i], b, pn)
    L, Q = LQ(N, t)
    rec = dict(tipo=r[0], a0=r[1][1:], alpha=r[2][1:], b0=r[3], beta=r[4], somma_ok=sum(N) == pn[n],
               uniforme=len(set(N)) == 1, Nmod7_tutti0=all(x % 7 == 0 for x in N), L=L, Q=Q,
               L_file=r[5], Q_file=r[6], LQ_coincide=(r[5] is None) or (L == list(r[5]) and Q == list(r[6])),
               Nmin=min(N), Nmax=max(N), N=[str(x) for x in N])
    res.append(rec)
    print(i, r[0], 'somma_ok', rec['somma_ok'], 'uniforme', rec['uniforme'], 'Nmod7=0', rec['Nmod7_tutti0'],
          'L', L, 'Q', Q, 'coincide', rec['LQ_coincide'], 'max-min', rec['Nmax'] - rec['Nmin'])
    sys.stdout.flush()
json.dump(res, open(D + '/risultati_2301.json', 'w'), indent=1)
