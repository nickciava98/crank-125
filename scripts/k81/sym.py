# riga 7, giro 72: criterio elementare per le identità Π. Pesi phi_L, phi_R su (Z/20)^4; se le loro medie sul
# gruppo G degli automorfismi interi di Q = y1^2+y2^2+y3^2+5y4^2 (permutazioni con segno di y1..y3, segno di y4)
# coincidono, le due serie theta sono uguali (Q e' G-invariante e G permuta Z^4).
import itertools, sys
N = 20
def phiL(y, r, pa, na):
    U, A, B, v = y
    if U % 5 != 2 or A % 5 != (3 - 2 * r) % 5 or B % 5 != r % 5:
        return 0
    if len({U % 2, A % 2, B % 2, v % 2}) != 1 or (U + v + A + B - 2 * U) % 4:
        return 0
    return 1 if v % 5 == pa else (-1 if v % 5 == na else 0)
def unary(y, a0):
    if (y - a0) % 10:
        return 0
    return 1 if (y - a0) % 20 == 0 else -1
def phiR(y, r, which):
    facs = [3] * r + [1] * (3 - r)
    a4 = 1 if which == "H" else 3
    s = unary(y[3], a4)
    for yi, a in zip(y[:3], facs):
        s *= unary(yi, a)
    return s
G = []
for perm in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=4):
        G.append((perm, s))
def act(g, y):
    perm, s = g
    return tuple(s[i] * y[perm[i]] % N for i in range(3)) + (s[3] * y[3] % N,)
def check(r, which):
    v0 = 4 * r % 5
    if r <= 1:
        pa, na = (v0, (v0 + 2) % 5) if which == "H" else ((v0 + 1) % 5, (v0 + 2) % 5)
    else:
        pa, na = ((v0 + 1) % 5, (v0 + 2) % 5) if which == "H" else (v0, (v0 + 1) % 5)
    sgn = -1 if r == 2 else 1
    bad = 0
    pts = list(itertools.product(range(N), repeat=4))
    L = {y: phiL(y, r, pa, na) for y in pts}
    R = {y: phiR(y, r, which) for y in pts}
    for y in pts:
        sl = sum(L[act(g, y)] for g in G)
        sr = sum(R[act(g, y)] for g in G)
        if sgn * sl != sr:
            bad += 1
    return bad
for r in range(4):
    for w in "HG":
        print("r", r, w, "punti mod 20 dove le medie su G differiscono:", check(r, w))
