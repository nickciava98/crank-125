"""Row 10: an exact table cells -> 125 classes, equal class sizes on P_n.  Greedy exact subset-sum per class (bitset),
then repair: reopen k random closed classes, pool their cells with the leftover ones and refill the pooled classes
one by one with randomised exact subset-sums; repeat until every class is exact.
Usage: table_repair.py n [seed] [k]   (law_<n>.npy) -> table_<n>.txt, rechecked from the law."""
import sys, random
import numpy as np
n = int(sys.argv[1]); random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
K = int(sys.argv[3]) if len(sys.argv) > 3 else 12
GN = float(sys.argv[5]) if len(sys.argv) > 5 else 0.3
L = np.load(f'law_{n}.npy', allow_pickle=True)
cells = [(idx, int(L[idx])) for idx in np.ndindex(L.shape) if L[idx]]
w = [v for _, v in cells]; N = sum(w); B = int(sys.argv[4]) if len(sys.argv) > 4 else 125; tgt = N // B
assert N % B == 0
MASK = (1 << (tgt + 1)) - 1


def subset(items, noise):
    global tgt, MASK
    order = sorted(items, key=lambda i: -w[i] * (1 + noise * random.random()))
    reach = [1]
    for i in order:
        reach.append((reach[-1] | (reach[-1] << w[i])) & MASK)
    if not (reach[-1] >> tgt) & 1:
        return None
    s, ch = tgt, []
    for k in range(len(order) - 1, -1, -1):
        if (reach[k] >> s) & 1:
            continue
        ch.append(order[k]); s -= w[order[k]]
    return ch


def fill(pool, nb, noise):
    pool = list(pool); groups = []
    for _ in range(nb - 1):
        ch = subset(pool, noise)
        if ch is None:
            return None
        groups.append(ch); cs = set(ch); pool = [i for i in pool if i not in cs]
    if sum(w[i] for i in pool) != tgt:
        return None
    groups.append(pool)
    return groups


groups = []; pool = list(range(len(w)))
for big in sorted((i for i in pool if w[i] > tgt // 2), key=lambda i: -w[i]):
    rest = [i for i in pool if i != big and w[i] <= tgt // 2]
    saved = tgt
    tgt = saved - w[big]; MASK = (1 << (tgt + 1)) - 1
    ch = subset(rest, GN)
    tgt = saved; MASK = (1 << (tgt + 1)) - 1
    if ch is None:
        print('no complement for a big cell', w[big] / tgt); sys.exit(1)
    groups.append([big] + ch); cs = set(ch) | {big}; pool = [i for i in pool if i not in cs]
print('big cells placed', len(groups), flush=True)
while True:
    ch = subset(pool, GN)
    if ch is None:
        break
    groups.append(ch); cs = set(ch); pool = [i for i in pool if i not in cs]
print('greedy closed', len(groups), 'classes, leftover cells', len(pool), flush=True)
tries = 0
while len(groups) < B:
    tries += 1
    reopen = random.sample(range(len(groups)), min(K, len(groups)))
    pp = pool + [i for g in reopen for i in groups[g]]
    nb = B - len(groups) + len(reopen)
    res = fill(pp, nb, random.choice((0.1, 0.5, 1.0, 3.0)))
    if res is not None:
        keep = [g for j, g in enumerate(groups) if j not in set(reopen)]
        groups = keep + res; pool = []
        break
    if tries % 200 == 0:
        print('tries', tries, flush=True)
cls = {}
for b, g in enumerate(groups):
    for i in g:
        cls[i] = b
cnt = [0] * B
for i in range(len(w)):
    cnt[cls[i]] += w[i]
print('n', n, 'cells', len(w), 'tries', tries, 'class sizes', set(cnt), 'exact', len(set(cnt)) == 1 and len(cnt) == B)
with open(f'table_{n}_{B}.txt', 'w') as fh:
    fh.write('# flag lam1 ell omega g (all mod 5) -> class in 0..124\n')
    for i, (idx, _) in enumerate(cells):
        fh.write(' '.join(map(str, idx)) + ' %d\n' % cls[i])
