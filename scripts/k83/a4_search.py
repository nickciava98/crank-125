"""Cerca una mappa c -> c' sui vettori c = (c0..c4), sum 0 (c0 = -(c1+..+c4)), della forma c'_i = s*c_{pi(i)} + t_i,
che conserva size2 e la classe lin = 4 mod 5 e sposta quad di una costante non nulla mod 5 (azione libera di GKS, A_4 = 0).
Prova su tutti i c della scatola con lin = 4 mod 5."""
import itertools
def size2(c):
    c1, c2, c3, c4 = c[1:]
    return 5 * ((c1 + c2 + c3 + c4) ** 2 + c1 ** 2 + c2 ** 2 + c3 ** 2 + c4 ** 2) + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4)
lin = lambda c: sum(i * c[i] for i in range(5))
quad = lambda c: sum(i * i * c[i] for i in range(5))
pts = []
for t in itertools.product(range(-3, 4), repeat=4):
    c = (-sum(t),) + t
    if lin(c) % 5 == 4: pts.append(c)
sols = []
for pi in itertools.permutations(range(5)):
    for s in (1, -1):
        for tt in itertools.product(range(-5, 6), repeat=5):
            if sum(tt) != 0: continue
            ok = True; shift = None
            for c in pts:
                d = tuple(s * c[pi[i]] + tt[i] for i in range(5))
                if size2(d) != size2(c) or lin(d) % 5 != 4: ok = False; break
                sh = (quad(d) - quad(c)) % 5
                if shift is None: shift = sh
                elif sh != shift: ok = False; break
            if ok and shift: sols.append((pi, s, tt, shift))
for x in sols[:20]: print(x)
print(len(sols), "soluzioni")
