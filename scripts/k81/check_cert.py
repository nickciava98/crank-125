# riga 7, giro 72: controllore del certificato Π, scritto a parte da fine.py.
# Per ogni identità: delta = phi_L - eps phi_R (funzione su Z^4 periodica mod 20) e una lista di relazioni (a, n, c).
# Verifica, in aritmetica esatta e senza G-orbite: per ogni classe x di Z^4/K (K = 20 L*), la somma di delta sulle
# G-immagini di x è uguale alla somma dei c * [1_{a+20L_n} - 1_{s_n a + 20L_n}] sulle stesse G-immagini.
# Equivalentemente, theta(delta) = sum c (theta(a + 20L_n) - theta(s_n a + 20L_n)) = 0.
import itertools, json, sys
from fractions import Fraction
QD = (1, 1, 1, 5)
def Bf(y, n):
    return sum(QD[i] * y[i] * n[i] for i in range(4))
def inLstar(y):  # y in L*: tutte pari e somma = 0 mod 4
    return all(t % 2 == 0 for t in y) and sum(y) % 4 == 0
def key(y):  # classe di y mod K = 20 L*: rappresentante canonico, controllato contro inLstar
    u = [y[i] // 40 for i in range(1, 4)]
    return ((y[0] + 40 * sum(u)) % 80, y[1] % 40, y[2] % 40, y[3] % 40)
GROUP = [(p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=4)]
def gimg(y):
    return [(s[0] * y[p[0]], s[1] * y[p[1]], s[2] * y[p[2]], s[3] * y[3]) for p, s in GROUP]
def orbit_key(y):
    return min(key(z) for z in gimg(y))
# pesi, riscritti da zero
def phiL(y, r, pa, na):
    U, A, B, v = y
    if (U - 2) % 5 or (A - 3 + 2 * r) % 5 or (B - r) % 5:
        return 0
    if not (U % 2 == A % 2 == B % 2 == v % 2) or (A + B + v - U) % 4:
        return 0
    return 1 if v % 5 == pa else (-1 if v % 5 == na else 0)
def eps1(t, a0):
    return 0 if (t - a0) % 10 else (1 if (t - a0) % 20 == 0 else -1)
def phiR(y, r, kind):
    a = [3] * r + [1] * (3 - r) + [1 if kind == "H" else 3]
    out = 1
    for t, a0 in zip(y, a):
        out *= eps1(t, a0)
    return out
def classes(r, kind):
    v0 = 4 * r % 5
    if r <= 1:
        pa, na = (v0, (v0 + 2) % 5) if kind == "H" else ((v0 + 1) % 5, (v0 + 2) % 5)
    else:
        pa, na = ((v0 + 1) % 5, (v0 + 2) % 5) if kind == "H" else (v0, (v0 + 1) % 5)
    return pa, na, (0 if r == 4 else (-1 if r == 2 else 1))  # r = 4: A_4 = 0 (giro 75)
# autocontrollo della chiave: y e y + k (k in K) hanno la stessa chiave; chiavi diverse per y - y' non in K
import random
random.seed(1)
for _ in range(20000):
    y = tuple(random.randrange(-200, 200) for _ in range(4))
    k = tuple(20 * t for t in (random.randrange(-6, 6) * 2, 0, 0, 0))
    w = [random.randrange(-5, 5) * 2 for _ in range(4)]
    if sum(w) % 4:
        w[0] += 2
    k = tuple(20 * t for t in w)
    assert inLstar(tuple(t // 20 for t in k))
    assert key(y) == key(tuple(a + b for a, b in zip(y, k)))
    y2 = tuple(random.randrange(-200, 200) for _ in range(4))
    d = tuple(a - b for a, b in zip(y, y2))
    same = all(t % 20 == 0 for t in d) and inLstar(tuple(t // 20 for t in d))
    assert (key(y) == key(y2)) == same
LIFT = sorted({key(tuple(20 * t for t in w)): tuple(20 * t for t in w) for w in itertools.product(range(4), range(2), range(2), range(2))}.values())
assert len(LIFT) == 32
def L20n(n):
    out = {}
    for w in itertools.product(range(4), range(2), range(2), range(2)):
        if Bf(w, n) % 4 == 0:
            t = tuple(20 * c for c in w)
            out[key(t)] = t
    assert len(out) == 8
    return list(out.values())
ok_all = True
for fn in sys.argv[1:]:
    cert = json.load(open(fn))
    r, kind = cert["r"], cert["kind"]
    pa, na, eps = classes(r, kind)
    lhs = {}
    for y in itertools.product(range(20), repeat=4):
        d = phiL(y, r, pa, na) - eps * phiR(y, r, kind)
        if d:
            for t in LIFT:
                o = orbit_key(tuple(a + b for a, b in zip(y, t)))
                lhs[o] = lhs.get(o, 0) + d
    rhs = {}
    bad = 0
    for rel in cert["relations"]:
        a, n, c = tuple(rel["a"]), tuple(rel["n"]), Fraction(rel["c"])
        if Bf(a, n) % 4 or sorted(map(abs, n)) != [1, 1, 1, 1] or n[0] != 1:
            bad += 1
            continue
        m = Bf(a, n) // 4
        sa = tuple(a[i] - m * n[i] for i in range(4))
        assert sum(QD[i] * a[i] ** 2 for i in range(4)) == sum(QD[i] * sa[i] ** 2 for i in range(4))
        for t in L20n(n):
            o1 = orbit_key(tuple(a[i] + t[i] for i in range(4)))
            o2 = orbit_key(tuple(sa[i] + t[i] for i in range(4)))
            rhs[o1] = rhs.get(o1, 0) + c
            rhs[o2] = rhs.get(o2, 0) - c
    keys = set(lhs) | set(rhs)
    diff = sum(1 for k in keys if Fraction(lhs.get(k, 0)) != rhs.get(k, 0))
    ok = diff == 0 and bad == 0
    ok_all &= ok
    print(fn, "r", r, kind, "relazioni", len(cert["relations"]), "non valide", bad, "orbite discordi", diff, "->", "PASS" if ok else "FAIL")
print("TUTTI PASS" if ok_all else "QUALCHE FAIL")
