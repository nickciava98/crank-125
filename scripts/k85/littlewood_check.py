"""Controllo numerico di lean-pi/Pi/Littlewood.lean (giro 78), con le definizioni del file Lean riscritte in Python
(betaSet con 5m perle, quotSet, flushOf, ofBeta) e confrontate con l'abaco dei certificati (scripts/clib.py, convenzione
dell'articolo B = 5*ceil(l/5)): nucleo e quoziente uguali, indipendenti dal numero di perle, |λ| = |κ| + 5Σ|λ_a|,
biiezione (ogni coppia nucleo–quoziente di taglia ≤ NMAX colpita una volta sola). Controllo negativo: quoziente letto
con i fili rovesciati."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from clib import abacus
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest

def betaset(lam, r):
    L = list(lam) + [0] * (r - len(lam)); return {L[i] + r - 1 - i for i in range(r)}

def ofbeta(B):  # partition with beta-set B and #B beads
    r = len(B); s = sorted(B, reverse=True); return tuple(x for x in (s[i] - (r - 1 - i) for i in range(r)) if x > 0)

def runner(B, a): return sum(1 for b in B if b % 5 == a)
def quotset(B, a): return {b // 5 for b in B if b % 5 == a}
def flushof(B): return {a + 5 * j for a in range(5) for j in range(runner(B, a))}

def lean_core_quot(lam, m):
    B = betaset(lam, 5 * m); return ofbeta(flushof(B)), tuple(ofbeta(quotset(B, a)) for a in range(5))

bad = 0; seen = {}; tot = 0; neg = 0
for n in range(NMAX + 1):
    for lam in partitions(n):
        tot += 1
        m0 = len(lam)
        core, quo = lean_core_quot(lam, m0)
        for m in (max(1, (m0 + 4) // 5), m0 + 1, m0 + 3):
            if 5 * m >= m0 and lean_core_quot(lam, m) != (core, quo): bad += 1
        c, q = abacus(lam)                      # article convention
        if tuple(tuple(x) for x in q) != quo: bad += 1
        if n != sum(core) + 5 * sum(sum(x) for x in quo): bad += 1
        if (core, quo) in seen: bad += 1
        seen[(core, quo)] = lam
        # negative control: runners reversed
        B = betaset(lam, 5 * max(1, (m0 + 4) // 5))
        if tuple(ofbeta(quotset(B, 4 - a)) for a in range(5)) != quo: neg += 1
# surjectivity: count pairs (core, 5-quotient) with |core| + 5w = n  vs p(n)
cores = {}
for n in range(NMAX + 1):
    for lam in partitions(n):
        cc, qq = lean_core_quot(lam, len(lam))
        if all(len(x) == 0 for x in qq): cores[n] = cores.get(n, 0) + 1
p = [sum(1 for _ in partitions(n)) for n in range(NMAX + 1)]
# number of 5-tuples of partitions of total w: coefficient of P(q)^5
P5 = [0] * (NMAX + 1); P5[0] = 1
for _ in range(5):
    new = [sum(P5[i] * p[w - i] for i in range(w + 1)) for w in range(NMAX + 1)]; P5 = new
cnt = [sum(cores.get(n - 5 * w, 0) * P5[w] for w in range(n // 5 + 1)) for n in range(NMAX + 1)]
surj_bad = sum(1 for n in range(NMAX + 1) if cnt[n] != p[n])
print(f"partizioni fino a n={NMAX}: {tot}; discordanze (indipendenza, convenzione dell'articolo, taglia, iniettività): {bad}; "
      f"conteggio nucleo×quoziente contro p(n): {surj_bad} discordanze")
print(f"controllo negativo: fili rovesciati cambiano il quoziente su {neg} partizioni")
print("OK" if bad == surj_bad == 0 and neg > 0 else "FALLITO")
