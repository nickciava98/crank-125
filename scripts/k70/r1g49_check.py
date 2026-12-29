"""k70: controllo per enumerazione delle partizioni di n del modello R₁ʳ(g1) di r1g49.py: #{λ ⊢ n : s(λ) ≢ 0 (mod 7),
7 ∤ w, parte non diagonale del 7-quoziente su una sola taglia, c1(λ) = g1} deve valere 7·|R₁ʳ(g1)| (un elemento per
ogni g2 in ogni orbita della rotazione). Uso: python3 r1g49_check.py n"""
import sys
from collections import Counter
sys.path.insert(0, '../../toolkit')
from ctk import parts, rvec, garvan_s, garvan49, abacus
n = int(sys.argv[1]); t = 7
cnt = Counter(); cells = Counter()
for lam in parts(n):
    r = rvec(lam, t)
    if garvan_s(r) % t == 0: continue
    c, quo = abacus(lam, t)
    w = sum(sum(x) for x in quo)
    if w % t == 0: continue
    sizes = set(x for q in quo for x in q)
    T2 = [s for s in sizes if len(set(q.count(s) for q in quo)) > 1]
    if len(T2) != 1: continue
    g1, g2 = garvan49(lam)
    cnt[g1] += 1; cells[(g1, g2)] += 1
print(f"n={n}: per g1 {dict(sorted(cnt.items()))}; per cella (g1, g2): valori distinti {sorted(set(cells.values()))}")
