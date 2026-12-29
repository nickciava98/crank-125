"""Riga 16 (a): confronto byte per byte di due uscite (codice 25*g1 + 5*g2 + T per partizione).
  confronta.py A.bin B.bin [partizioni.txt | enum N]  -> discordanze, per coordinata, con le prime 20 partizioni"""
import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
a = open(sys.argv[1], 'rb').read(); b = open(sys.argv[2], 'rb').read()
print(f"{sys.argv[1]}: {len(a)} codici; {sys.argv[2]}: {len(b)} codici")
assert len(a) == len(b), "lunghezze diverse"
bad = [i for i in range(len(a)) if a[i] != b[i]]
coord = Counter()
for i in bad:
    x, y = a[i], b[i]
    coord[(x // 25 != y // 25, (x // 5) % 5 != (y // 5) % 5, x % 5 != y % 5)] += 1
print(f"discordanze: {len(bad)} su {len(a)}; per (g1, g2, T) diversi: {dict(coord)}")
print("classi A:", sorted(Counter(a).values())[:3], "...", len(Counter(a)), "classi")
print("classi B:", sorted(Counter(b).values())[:3], "...", len(Counter(b)), "classi")
if bad and len(sys.argv) > 3:
    if sys.argv[3] == 'enum':
        from old_dump import revlex
        n = int(sys.argv[4]); want = set(bad[:20]); out = {}
        for i, lam in enumerate(revlex(n, n)):
            if i in want: out[i] = lam
            if len(out) == len(want): break
    else:
        L = open(sys.argv[3]).read().split('\n'); out = {i: L[i] for i in bad[:20]}
    for i in bad[:20]:
        print(i, out[i], 'A', divmod(a[i], 25), a[i] % 5, 'B', divmod(b[i], 25), b[i] % 5)
