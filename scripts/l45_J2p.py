# Punto 2, Lemma J2 nel caso periodico: con valore(A) = t i + phi(i mod p) e A per fili, la prova di J2 (mosse
# multiple di M2 = 2 t p, che conservano i mod p) da' g_k = q_k + lineare + p_k(v mod M2) e
#   sum_k p_k(n_k mod M2) = phi(i mod p) + C   su ogni vettore di residui realizzato.
# Questo script scrive il sistema lineare omogeneo (incognite p_k(r), phi'(rho) = phi + C) su S vettori di residui
# realizzati (punti di L0) e chiede a PARI/gp, in aritmetica esatta, se phi'(rho) - phi'(0) sta nello spazio delle
# righe per ogni rho: se si', phi e' costante (certificato). Controlla anche che i mod p sia funzione dei residui.
# Coordinate: n (abaco) o D (Delta_k = alpha_k - alpha_{k+1}, con t i = (t/2)|Delta|^2 - t).
# Uso: l45_J2p.py t S coord [controllo]   (controllo: rho = n_0 mod p, separabile per costruzione: deve risultare NON forzato)
import random
import subprocess
import sys

sys.path.insert(0, '../ramo-C')
from c1_gks import GKS  # noqa: E402

t = int(sys.argv[1]); S = int(sys.argv[2]); COORD = sys.argv[3]; CTRL = len(sys.argv) > 4
r, p = {7: (5, 8), 11: (6, 10)}[t]
M2 = 2 * t * p
G = GKS(t, r)
random.seed(5)
seen = {}
rows = []
while len(rows) < S:
    a = [random.randint(-6, 6) for _ in range(t - 1)]
    a.append(1 - sum(a))
    if sum(i * x for i, x in enumerate(a)) % t:
        continue
    n = G.nvec(a)
    size2 = t * sum(x * x for x in n) + 2 * sum(k * x for k, x in enumerate(n))  # 2 * taglia
    assert (size2 - 2 * r) % (2 * t) == 0
    lev = (size2 - 2 * r) // (2 * t)
    x = n if COORD == 'n' else [a[k] - a[(k + 1) % t] for k in range(t)]
    if COORD == 'D':
        assert t * sum(v * v for v in x) - 2 * t == 2 * t * lev
    R = tuple(v % M2 for v in x)
    if CTRL:
        lev = x[0] % p
    if R in seen:
        assert seen[R] == lev % p, 'i mod p non e funzione dei residui'
        continue
    seen[R] = lev % p
    rows.append((R, lev % p))
ncol = t * M2 + p
gp = []
gp.append('A = matrix(%d, %d);' % (len(rows), ncol))
for i, (R, rho) in enumerate(rows):
    for k, x in enumerate(R):
        gp.append('A[%d,%d] += 1;' % (i + 1, k * M2 + x + 1))
    gp.append('A[%d,%d] = -1;' % (i + 1, t * M2 + rho + 1))
gp.append('rk = matrank(A); print("righe ", %d, " rango ", rk);' % len(rows))
gp.append('ok = 1; for(rho = 1, %d, v = vector(%d); v[%d + rho + 1] = 1; v[%d + 1] = -1; '
          'if(matrank(matconcat([A; v])) != rk, ok = 0; print("phi(", rho, ") - phi(0) NON forzato")));' %
          (p - 1, ncol, t * M2, t * M2))
gp.append('print("phi costante forzata: ", ok);')
gp.append('quit;')
out = subprocess.run(['gp', '-q', '--default', 'parisizemax=4000000000'], input='\n'.join(gp),
                     capture_output=True, text=True, timeout=3000)
print('t =', t, 'p =', p, 'M2 =', M2, 'coordinate', COORD, 'vettori di residui distinti:', len(rows), '(CONTROLLO)' if CTRL else '')
print(out.stdout.strip())
