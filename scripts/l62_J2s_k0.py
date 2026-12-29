# Giro 7, RN-003 di adversarial review: il certificato di l46 (J2'') ripetuto per ogni kappa0. Uso: l62_J2s_k0.py t S coord k0 [controllo]
# Con un codice per fili su queste, le mosse di J2 danno sum_k p_k(x_k mod M2) = gamma su ogni vettore di residui
# realizzato a un livello N = N0 (mod p). Si chiede a PARI/gp, esatto, se lo stesso vale sul vettore R0 del nucleo
# di livello 0: allora la prova di J2 si chiude (t blocchi >= t celle contro c <= r_t < t).
# Uso: l46_J2s.py t S coord [controllo]   (controllo: R0 con la prima coordinata spostata di 1: deve dare 0)
import itertools
import random
import subprocess
import sys

sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'ramo-C'))
from c1_gks import GKS  # noqa: E402

t = int(sys.argv[1]); S = int(sys.argv[2]); COORD = sys.argv[3]; K0 = int(sys.argv[4]); CTRL = len(sys.argv) > 5
r, p, N0 = {7: (5, 8, 6), 11: (6, 10, 3)}[t]
M2 = 2 * t * p
G = GKS(t, r)


def point(a):
    n = G.nvec(a)
    lev = (t * sum(x * x for x in n) + 2 * sum(k * x for k, x in enumerate(n)) - 2 * r) // (2 * t)
    x = n if COORD == 'n' else [a[k] - a[(k + 1) % t] for k in range(t)]
    return lev, tuple(v % M2 for v in x)


zero = None
for a in itertools.product(range(-1, 2), repeat=t - 1):
    a = list(a) + [1 - sum(a)]
    if sum(i * x for i, x in enumerate(a)) % t == K0 and point(a)[0] == 0:
        zero = point(a)[1]
        break
assert zero is not None
if CTRL:
    zero = ((zero[0] + 1) % M2,) + zero[1:]
random.seed(5)
seen = set()
rows = []
while len(rows) < S:
    a = [random.randint(-6, 6) for _ in range(t - 1)]
    a.append(1 - sum(a))
    if sum(i * x for i, x in enumerate(a)) % t != K0:
        continue
    lev, R = point(a)
    if lev % p != N0 or R in seen:
        continue
    seen.add(R)
    rows.append(R)
ncol = t * M2 + 1
gp = ['A = matrix(%d, %d);' % (len(rows), ncol)]
for i, R in enumerate(rows):
    for k, x in enumerate(R):
        gp.append('A[%d,%d] += 1;' % (i + 1, k * M2 + x + 1))
    gp.append('A[%d,%d] = -1;' % (i + 1, ncol))
v = 'v = vector(%d);' % ncol + ''.join(' v[%d] += 1;' % (k * M2 + x + 1) for k, x in enumerate(zero))
gp += [v + ' v[%d] = -1;' % ncol,
       'rk = matrank(A); print("righe ", %d, " rango ", rk, " forzato su R0: ", matrank(matconcat([A; v])) == rk);'
       % len(rows), 'quit;']
out = subprocess.run(['gp', '-q', '--default', 'parisizemax=4000000000', '--default', 'nbthreads=1'], input='\n'.join(gp),
                     capture_output=True, text=True, timeout=3000)
print('k0 =', K0, 't =', t, 'coordinate', COORD, 'R0 =', zero, '(CONTROLLO)' if CTRL else '')
print(out.stdout.strip(), out.stderr.strip()[-300:])
