# riga 7, giro 72: le identità Π come uguaglianze fra serie theta della stessa forma Q = y1^2+y2^2+y3^2+5 y4^2.
# Lato sinistro: nuclei (U, A, B, v) della classe r (Proposizione Δ di k79) con peso +1 / -1 sulle due classi di v.
# Lato destro: prodotto di quattro theta f(-x^a, -x^b) scritto come somma su y_i in classi mod 10 con segno.
# Confronta per ogni valore M di Q i conteggi positivi e negativi dei due lati.
import itertools, sys
from collections import Counter
M = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
r = int(sys.argv[2]) if len(sys.argv) > 2 else 0
which = sys.argv[3] if len(sys.argv) > 3 else "H"
B = int(M ** 0.5) + 2
v0 = 4 * r % 5
if r <= 1:
    pa, na = ((v0, (v0 + 2) % 5) if which == "H" else ((v0 + 1) % 5, (v0 + 2) % 5))
else:
    pa, na = (((v0 + 1) % 5, (v0 + 2) % 5) if which == "H" else (v0, (v0 + 1) % 5))
sgn = -1 if r == 2 else 1
Lp, Ln = Counter(), Counter()
rng = range(-B, B + 1)
for c1, c2, c3, c4 in itertools.product(range(-12, 13), repeat=4):
    c = (-(c1 + c2 + c3 + c4), c1, c2, c3, c4)
    k = (5 * sum(t * t for t in c)) // 2 + sum(i * t for i, t in enumerate(c))
    if k % 5 != r or 8 * (k + 1) > M:
        continue
    Q = sum(i * i * t for i, t in enumerate(c)) % 5
    if Q == pa:
        Lp[8 * (k + 1)] += 1
    elif Q == na:
        Ln[8 * (k + 1)] += 1
# lato destro: f(-x,-x^4)^r f(-x^2,-x^3)^(3-r) * (f(-x^10,-x^15) | x f(-x^5,-x^20))
# f(-x^a,-x^b) = sum (-1)^n x^{(5n^2+(b-a)n)/2}... con x = q^5: esponente in q = (y^2 - a0^2)/8, y = 10n + a0
def unary(a0, scale):
    # termini (y, segno) con y = 10n + a0, esponente q = scale*(y^2 - a0^2)/8
    out = []
    for n in range(-B, B + 1):
        y = 10 * n + a0
        if scale * y * y <= M:
            out.append((y, (-1) ** (n % 2)))
    return out
# a0: f(-x,-x^4) <-> y = 10n + 3 (esponente (y^2-9)/8 = 5(5n^2+3n)/2 ... controllato numericamente sotto)
facs = [3] * r + [1] * (3 - r)
U4 = (1, 5) if which == "H" else (3, 5)
Rp, Rn = Counter(), Counter()
lists = [unary(a, 1) for a in facs] + [unary(U4[0], 5)]
shift = sum(a * a for a in facs) + 5 * U4[0] ** 2
for combo in itertools.product(*lists):
    Qv = sum(y * y for y, _ in combo[:3]) + 5 * combo[3][0] ** 2
    if Qv > M + shift:
        continue
    s = 1
    for _, e in combo:
        s *= e
    (Rp if s > 0 else Rn)[Qv] += 1
# normalizza: q-esponente sinistro (Q - 8)/8 + 1 = |k|+1 ... confronto della serie: shift tra i lati
diff = None
keysL = sorted(set(Lp) | set(Ln))
keysR = sorted(set(Rp) | set(Rn))
offs = 0  # nessuno scarto: la normalizzazione q^{Q/8} è la stessa sui due lati (adversarial review RN-003, giro 72)
keys = sorted(k for k in set(Lp) | set(Ln) | set(Rp) | set(Rn) if k <= M - 40)
ok_net = all(sgn * (Lp[k] - Ln[k]) == Rp[k] - Rn[k] for k in keys)
ok_split = all(Lp[k] == (Rp if sgn > 0 else Rn)[k] and Ln[k] == (Rn if sgn > 0 else Rp)[k] for k in keys)
print("r", r, which, "classi +", pa, "-", na, "offset", offs, "uguaglianza netta:", ok_net, "senza cancellazioni:", ok_split)
for k in keysL[:8]:
    print("  Q", k, "L+", Lp[k], "L-", Ln[k], "R+", Rp[k - offs], "R-", Rn[k - offs])
