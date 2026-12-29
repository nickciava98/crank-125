# exact-check output (EQUI lines) -> shell jobs for p15stream lifts; args: exact.txt n kind workers M
import sys
ex, n, workers, M = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
L = [l.split()[0] for l in open(ex) if ' EQUI' in l]
for w in range(workers):
    with open(f'lift{M}_{n}_{w}.sh', 'w') as f:
        f.write('cd "$(dirname "$0")"\n')
        for s in L[w::workers]:
            v = list(map(int, s.split(','))); j0 = next(i for i, x in enumerate(v) if x % 5); j1, j2 = [i for i in range(15) if i != j0][:2]
            out = f'l{n}core_{M}/{s}.txt'
            f.write(f'[ -s {out}.done ] || {{ ./p15stream d{n}core.bin {M} {s} {j0} {j1} {j2} chunks25.txt 5 {out} > {out}.tmp 2>/dev/null && mv {out}.tmp {out}.done; }}\n')
print(len(L))
