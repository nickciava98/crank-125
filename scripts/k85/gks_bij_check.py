"""Controllo numerico degli enunciati di lean-pi/Pi/Abacus.lean (giro 78), da zero: partizioni fino a n = NMAX,
uncini dal diagramma, 5-nuclei, cariche con la convenzione dell'articolo (B = 5*ceil(l/5) perle, B = 5 se l = 0),
formula della taglia, biiezione sui vettori c con size2 = 2n, conteggio contro E(q^5)^5/E(q). Controlli negativi."""
import itertools, sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest

def hooks(lam):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    return [lam[i] - j + conj[j] - i - 1 for i in range(len(lam)) for j in range(lam[i])]

def betaset(lam, r):
    lam = list(lam) + [0] * (r - len(lam))
    return {lam[i] + r - 1 - i for i in range(r)}

def flush(B, t=5): return all(b - t in B for b in B if b >= t)

def charges(lam, rev=False):
    l = len(lam); B = 5 * ((l + 4) // 5) if l else 5
    S = betaset(lam, B); k = [sum(1 for b in S if b % 5 == a) for a in range(5)]
    n = [x - B // 5 for x in k]
    return tuple(n[::-1]) if rev else tuple(n)

def size2(c):  # c = (c0..c4), sum 0
    return 5 * sum(x * x for x in c) + 2 * sum(i * x for i, x in enumerate(c))

bad = 0; image = {}; tot = 0
for n in range(NMAX + 1):
    for lam in partitions(n):
        tot += 1
        H = hooks(lam)
        core = all(h % 5 for h in H); core_exact = all(h != 5 for h in H)
        for r in (len(lam), len(lam) + 3, len(lam) + 7):
            if flush(betaset(lam, r)) != core or core != core_exact: bad += 1
        if core:
            c = charges(lam)
            # independence of the number of beads 5m >= l
            for extra in (1, 2):
                l = len(lam); B = 5 * ((l + 4) // 5 + extra); S = betaset(lam, B)
                if tuple(sum(1 for b in S if b % 5 == a) - B // 5 for a in range(5)) != c: bad += 1
            if sum(c) != 0 or size2(c) != 2 * n: bad += 1
            if c in image: bad += 1
            image[c] = lam
# surjectivity: every c with size2 = 2n <= 2 NMAX is hit
R = 6; miss = 0; cnt = [0] * (NMAX + 1)
for c4 in itertools.product(range(-R, R + 1), repeat=4):
    c = (-sum(c4),) + c4; s = size2(c)
    if s <= 2 * NMAX:
        cnt[s // 2] += 1
        if c not in image: miss += 1
# GF E(q^5)^5/E(q)
N = NMAX + 1; inv = [0] * N; inv[0] = 1
for k in range(1, N):
    for i in range(k, N): inv[i] += inv[i - k]
e5 = [0] * N; e5[0] = 1
for _ in range(5):
    for k in range(5, N, 5):
        for i in range(N - 1, k - 1, -1): e5[i] -= e5[i - k]
gf = [sum(e5[j] * inv[n - j] for j in range(n + 1)) for n in range(N)]
cores_by_n = [sum(1 for c, lam in image.items() if sum(lam) == n) for n in range(N)]
gfbad = sum(1 for n in range(N) if not (gf[n] == cores_by_n[n] == cnt[n]))
# negative controls
neg1 = sum(1 for c, lam in image.items() if size2(charges(lam, rev=True)) != 2 * sum(lam))
neg2 = sum(1 for n in range(NMAX + 1) for lam in partitions(n) if flush(betaset(lam, len(lam) + 1), 4) != all(h % 5 for h in hooks(lam)))
print(f"partizioni fino a n={NMAX}: {tot}; 5-nuclei: {len(image)}; discordanze: {bad}; vettori non colpiti: {miss}; "
      f"conteggi contro E(q^5)^5/E(q): {gfbad} discordanze")
print(f"controlli negativi: cariche rovesciate sbagliano la taglia su {neg1} nuclei; flush con t=4 discorda su {neg2} partizioni")
print("OK" if bad == miss == gfbad == 0 and neg1 > 0 and neg2 > 0 else "FALLITO")
