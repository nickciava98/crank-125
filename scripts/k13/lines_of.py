# zeros file(s) -> one representative per projective line (first nonzero coordinate = 1), mod 5
import sys
lines = set()
for fn in sys.argv[1:]:
    for l in open(fn):
        r = tuple(int(x) % 5 for x in l.split(','))
        if not any(r): continue
        f = next(x for x in r if x); inv = pow(f, 3, 5); lines.add(tuple(x*inv % 5 for x in r))
sys.stdout.write(''.join(','.join(map(str, r)) + '\n' for r in sorted(lines)))
