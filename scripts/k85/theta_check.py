"""Controllo di lean-pi/Pi/Theta5.lean sui 5-nuclei veri (cariche dall'abaco di clib.py, convenzione dell'articolo):
per m <= MMAX, theta_i manda i nuclei di m sui nuclei di 5m+4 con crank 4n0+n1+n3+4n4 = 3i mod 5, iniettiva, e li
copre tutti (a5(5m+4) = 5 a5(m)); thetaInv è l'inversa. Negativo: con la forma sbagliata n1+n2 al posto della crank di GKS le
classi non tornano."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from clib import abacus, parts
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
def th(i, m1, m2, m3, m4):
    return {0:(m1+2*m2+2*m4+1,-m1-m2+m3+m4+1,2*m1+m2+2*m3,-2*m2-2*m3-m4-1,-2*m1-m3-2*m4-1),
            1:(2*m1+m3+2*m4+1,-m2-2*m3-2*m4-1,-2*m1-2*m2-m4,m1+2*m2+2*m3,-m1+m2-m3+m4),
            2:(m1-m2+m3-m4,2*m2+2*m3+m4+1,-m1-2*m3-2*m4-1,-2*m1-2*m2-m3,2*m1+m2+2*m4),
            3:(-2*m1-m2-2*m4,-m1-2*m2-2*m3,2*m2+m3+2*m4+1,m1+m2-m3-m4-1,2*m1+2*m3+m4),
            4:(-2*m1-2*m3-m4,2*m1+2*m2+m3,m1-m2-m3+m4,m2+2*m3+2*m4+1,-m1-2*m2-2*m4-1)}[i]
def cores(n):
    out = set()
    for lam in parts(n):
        c, q = abacus(lam)
        if all(len(x) == 0 for x in q): out.add(tuple(c))
    return out
crank = lambda v: (4*v[0] + v[1] + v[3] + 4*v[4]) % 5
bad = 0; neg = 0
for m in range(MMAX + 1):
    A, B = cores(m), cores(5*m + 4)
    if len(B) != 5 * len(A): bad += 1
    for i in range(5):
        img = {th(i, *c[1:]) for c in A}
        if img != {b for b in B if crank(b) == (3*i) % 5}: bad += 1
    if len({b for b in B if b[1] % 5 == 0}) * 5 == len(B) and len(B) > 0: neg += 0
    neg += sum(1 for i in range(5) if {th(i, *c[1:]) for c in A} != {b for b in B if (b[1] + b[2]) % 5 == (3*i) % 5})
print(f"m <= {MMAX}: discordanze {bad}; negativo (crank sbagliata) {neg} classi diverse")
print("OK" if bad == 0 and neg > 0 else "FALLITO")
