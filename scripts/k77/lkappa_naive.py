"""Riga 12, RN-002 di adversarial review: il 5-nucleo togliendo i ganci di lunghezza 5 sul diagramma (senza abaco), confrontato con
ℓ(κ) e le cariche di L15Fast/Stats.lean (lkappa_lean.txt, da LkappaDump.lean) su tutte le partizioni di n ≤ 25."""
import sys
def conj(l):
    return [sum(1 for x in l if x > j) for j in range(l[0])] if l else []
def core5(l):
    l = list(l)
    while True:
        c = conj(l); found = False
        for i in range(len(l)):
            for j in range(l[i]):
                if l[i] - j + c[j] - i - 1 == 5:
                    a = c[j] - 1
                    m = l[:]
                    for r in range(i, a):
                        m[r] = max(j, l[r + 1] - 1)
                    m[a] = j
                    l = [x for x in m if x > 0]; found = True; break
            if found: break
        if not found:
            return l
bad = 0; tot = 0; bych = {}
for line in open(sys.argv[1]):
    part, vals = line.strip().split('|')
    lam = [int(x) for x in part.strip('[]').split(',') if x.strip()]
    v = list(map(int, vals.split(',')))
    k = core5(lam); tot += 1
    assert (sum(lam) - sum(k)) % 5 == 0
    if len(k) != v[4]:
        bad += 1
    bych.setdefault(tuple(v[:4]), set()).add(tuple(k))
incons = sum(1 for s in bych.values() if len(s) > 1)
print(f"partizioni n<=25: {tot}; l(kappa) diverso dal nucleo per ganci: {bad}; "
      f"vettori di cariche: {len(bych)}, con piu' di un nucleo: {incons}")
