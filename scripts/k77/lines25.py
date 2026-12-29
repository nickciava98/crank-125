"""Riga 12, L15 in Lean: dalle liste Z del livello 5 (L15/Cert5N*.lean) le rette del livello 25.
Per ogni (t, b0) in Z e α, β in F_5 il punto alpha(t, b0) + α u1 + β u2 (mod 5) è un multiplo μ·L̄ di una retta;
per ogni retta: coordinate fissate js (L̄, u1, u2 indipendenti su js), dd = il complemento, M = inversa 3×3.
Uso: lines25.py <Cert5N.lean> <lines5_exact.txt>   (stampa il riepilogo e scrive lines25_<n>.json)"""
import sys, re, json, itertools
src = open(sys.argv[1]).read()
n = int(re.search(r'def Z(\d+)', src).group(1))
Z = [tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+)\)', src.split(':=', 1)[1].split('\n')[0])]
cs = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,1,4)] + [(1,y,z) for y in range(5) for z in range(5)]
dd5 = [3,4,5,6,7,8,9,10,11,14]
u1 = [0,0,0,0,0,0,0,0,1,2,1,3,1,0,0]; u2 = [0,0,0,0,0,0,0,0,3,1,2,2,0,1,0]
def alpha(t, b):
    v = [0]*15; v[0:3] = cs[t]
    for i, k in enumerate(dd5): v[k] = (b // 5**i) % 5
    return v
def proj(v):
    f = next(x for x in v if x % 5)
    inv = pow(f, -1, 5)
    return tuple((inv*x) % 5 for x in v), f % 5
def det3(A):
    return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
            + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])) % 5
def inv3(A):
    d = det3(A); di = pow(d, -1, 5)
    C = [[0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m = [[A[r][c] for c in range(3) if c != j] for r in range(3) if r != i]
            C[i][j] = ((-1)**(i+j) * (m[0][0]*m[1][1]-m[0][1]*m[1][0])) % 5
    return [[(di*C[j][i]) % 5 for j in range(3)] for i in range(3)]
lines = {}; cover = []
for (t, b) in Z:
    a0 = alpha(t, b)
    for al, be in itertools.product(range(5), repeat=2):
        p = [(a0[k] + al*u1[k] + be*u2[k]) % 5 for k in range(15)]
        L, mu = proj(p)
        lines.setdefault(L, None)
        cover.append((t, b, al, be, L, mu))
out = []
for L in sorted(lines):
    for js in itertools.combinations(range(15), 3):
        A = [[L[j], u1[j], u2[j]] for j in js]
        if det3(A):
            break
    M = inv3(A)
    dd = [k for k in range(15) if k not in js]
    out.append({'L': list(L), 'js': list(js), 'dd': dd, 'M': M})
idx = {tuple(o['L']): i for i, o in enumerate(out)}
known = set(tuple(map(int, l.split()[0].split(','))) for l in open(sys.argv[2]) if l.strip())
knownp = set(proj(list(k))[0] for k in known)
print(f"n={n}: |Z|={len(Z)}, punti coperti={len(cover)}, rette={len(out)}, note (lines5_exact)={len(knownp)}, "
      f"rette nuove rispetto alle note={len(set(lines) - knownp)}, note non coperte={len(knownp - set(lines))}")
json.dump({'n': n, 'lines': out, 'cover': [(t, b, al, be, idx[L], mu) for (t, b, al, be, L, mu) in cover]},
          open(sys.argv[1].rsplit('/', 1)[0] + f'/../../scripts/k77/lines25_{n}.json', 'w'))
