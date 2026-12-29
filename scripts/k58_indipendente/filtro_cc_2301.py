import sys, os, json, time
from collections import Counter, defaultdict
import numpy as np
D = sys.argv[0].rsplit('/', 1)[0]
sys.path.insert(0, D)
from cc_filtro import *

t, n = 7, 2301
M, J1, NA, NB = 49, n // 7 + 1, len(ca_types(7)), len(qb_types(7))
pairs = [tuple(eval(x) for x in l.split('|')) for l in open(D + '/coppie_livello7.txt') if not l.startswith('#')]
surv = {}
for l in open(D + '/coppie_superstiti_CC.txt'):
    if l.startswith('#') or not l.strip(): continue
    a, b, c = l.split('|')
    surv[(eval(a), eval(b))] = int(c)
bs = sorted({b for a, b in pairs})
bidx = {b: i for i, b in enumerate(bs)}

qpath = D + '/tmp/QB.npy'
if not os.path.exists(qpath + '.ok'):
    Q = Quotient(t, n)
    QB = np.lib.format.open_memmap(qpath, mode='w+', dtype=np.uint8, shape=(len(bs), J1, M, NB))
    t0 = time.time()
    for i, b in enumerate(bs):
        QB[i] = Q.table(b)
    QB.flush(); del QB
    open(qpath + '.ok', 'w').write('ok')
    print('QB done', time.time() - t0, flush=True)
QB = np.load(qpath, mmap_mode='r')

by_a = defaultdict(list)
for a, b in pairs: by_a[a].append(b)
res = {}
hows = Counter()
pending = []
eqs_keep = {}
for half in (0, 1):
    alist = [tuple(int(x) for x in l.split()) for l in open(D + '/tmp/a_%d.txt' % half).read().splitlines()[1:]]
    CA = np.memmap(D + '/tmp/CA_%d.bin' % half, dtype=np.uint8, mode='r', shape=(len(alist), J1, M, NA))
    for ia, a in enumerate(alist):
        blist = by_a[a]
        T0, T1, T2 = combine_batch(t, np.array(CA[ia]), np.array(QB[[bidx[b] for b in blist]]))
        for ib, b in enumerate(blist):
            eqs = system(t, T0[ib], T1[ib], T2[ib])
            N, how = count_system([e[0] for e in eqs], [e[1] for e in eqs], 13)
            hows[how.split(' d=')[0] if N == 0 else how] += 1
            res[(a, b)] = N
            if N is None: pending.append((a, b))
            if (a, b) in surv or N: eqs_keep[(a, b)] = eqs
    print('half', half, 'done', len(res), flush=True)

# summary
cnt = Counter(res.values())
print('distribution of #solutions:', dict(cnt))
print('how:', dict(hows))
print('pending (k>=2, d>7):', len(pending))
disc = []
for k, N in res.items():
    exp = surv.get(k, 0)
    if N != exp: disc.append((k, N, exp))
missing = [k for k in surv if k not in res]
print('discrepancies vs file:', len(disc), 'file survivors not in level-7 list:', len(missing))
for d_ in disc[:20]: print('  DISC', d_)
with open(D + '/risultati_cc_2301.txt', 'w') as f:
    f.write('# a0 | b0 | #solutions in F_7^13 (exact) | file\n')
    for (a, b), N in sorted(res.items(), key=lambda kv: (kv[1] is None, -(kv[1] or 0))):
        if N or (a, b) in surv:
            f.write('%s | %s | %s | %s\n' % (a, b, N, surv.get((a, b), 0)))
# cross-check with V21 lifts
try:
    V = json.load(open(D + '/risultati_2301.json'))
    nchk = 0; bad = 0
    for rec in V:
        a = tuple(rec['a0']); b = tuple(rec['b0'])
        if (a, b) not in res: continue
        if (a, b) not in eqs_keep:
            Q_ = Quotient(t, n)
            hal = 0 if a in [tuple(int(x) for x in l.split()) for l in open(D + '/tmp/a_0.txt').read().splitlines()[1:]] else 1
            alist = [tuple(int(x) for x in l.split()) for l in open(D + '/tmp/a_%d.txt' % hal).read().splitlines()[1:]]
            CA = np.memmap(D + '/tmp/CA_%d.bin' % hal, dtype=np.uint8, mode='r', shape=(len(alist), J1, M, NA))
            T0, T1, T2 = combine(t, np.array(CA[alist.index(a)]), np.array(QB[bidx[b]]))
            eqs = system(t, T0, T1, T2)
        else:
            eqs = eqs_keep[(a, b)]
        x = np.array(list(rec['alpha']) + list(rec['beta']))
        L = [int((l0 + l @ x) % 7) for (l0, l), _ in eqs]
        Qv = [int((q0 + q @ x + x @ A @ x) % 7) for _, (q0, q, A) in eqs]
        nchk += 1
        if L != rec['L'] or Qv != rec['Q']: bad += 1
    print('cross-check with V21 exact counts: %d lifts, %d mismatches' % (nchk, bad))
except Exception as e:
    print('cross-check error', e)
