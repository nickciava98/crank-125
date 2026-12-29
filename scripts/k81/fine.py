# riga 7, giro 72: identità Π sulle classi fini. K = 20 L*, L* = {y pari, Σy ≡ 0 mod 4} (= {40u : Σu pari}),
# indice 5 120 000 in Z^4. Relazioni: theta(a + K) = theta(g a + K), g in G; theta(a + 20 L_n) = theta(s_n a + 20 L_n)
# per n = (1, ±1, ±1, ±1), L_n = {B(y,n) ≡ 0 mod 4} (ogni classe di 20 L_n = 8 classi di K).
# Test: la differenza delta (lati Π sollevati alle classi fini) sta nello span, modulo un primo?
import itertools, sys, time
sys.argv += [] 
src = open("sym.py").read().split("G = []")[0]
exec(src)
r, which = int(sys.argv[1]), sys.argv[2]
CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 60000
P = 2147483629
def canon(y):
    u = [(y[i] // 40) for i in range(1, 4)]
    y1 = (y[0] + 40 * sum(u)) % 80
    return (y1, y[1] % 40, y[2] % 40, y[3] % 40)
Gs = []
for perm in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=4):
        Gs.append((perm, s))
def gact(g, y):
    perm, s = g
    return (s[0] * y[perm[0]], s[1] * y[perm[1]], s[2] * y[perm[2]], s[3] * y[3])
orbcache = {}
def orb(c):
    if c in orbcache:
        return orbcache[c]
    o = min(canon(gact(g, c)) for g in Gs)
    orbcache[c] = o
    return o
NS = [(1, a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]
Qd = (1, 1, 1, 5)
def B(y, n):
    return sum(Qd[i] * y[i] * n[i] for i in range(4))
# 20 L_n / K: 8 rappresentanti t con t in 20 L_n, classi distinte mod K
def reps20Ln(n):
    out = {}
    for yy in itertools.product(range(4), range(2), range(2), range(2)):
        if B(yy, n) % 4 == 0:
            t = tuple(20 * c for c in yy)
            out[canon(t)] = t
    return list(out.values())
R20 = {n: reps20Ln(n) for n in NS}
assert all(len(v) == 8 for v in R20.values()), [len(v) for v in R20.values()]
def srel(a, n):
    # vettore (dict orbita -> coeff) di 1_{a+20L_n} - 1_{s a + 20L_n}
    m = B(a, n) // 4
    sa = tuple(a[i] - m * n[i] for i in range(4))
    v = {}
    for t in R20[n]:
        o1 = orb(canon(tuple(a[i] + t[i] for i in range(4))))
        o2 = orb(canon(tuple(sa[i] + t[i] for i in range(4))))
        v[o1] = v.get(o1, 0) + 1
        v[o2] = v.get(o2, 0) - 1
    return {k: c for k, c in v.items() if c}
# delta sulle classi fini: phi periodiche mod 20; ogni classe mod 20 = 32 classi fini
v0 = 4 * r % 5
if r <= 1:
    pa, na = (v0, (v0 + 2) % 5) if which == "H" else ((v0 + 1) % 5, (v0 + 2) % 5)
else:
    pa, na = ((v0 + 1) % 5, (v0 + 2) % 5) if which == "H" else (v0, (v0 + 1) % 5)
sgn = -1 if r == 2 else 1
CTRL = sys.argv[4] if len(sys.argv) > 4 else ''
if CTRL == 'segno':
    sgn = -sgn
if CTRL == 'solo':
    sgn = 0
if CTRL == 'zero':  # giro 75: r = 4, lato destro nullo (A_4 = 0, GKS Thm 2)
    sgn = 0
t0 = time.time()
delta = {}
lifts = [t for t in itertools.product(range(0, 80, 20), range(0, 40, 20), range(0, 40, 20), range(0, 40, 20))]
liftc = {}
for t in lifts:
    liftc[canon(t)] = t
lifts = list(liftc.values())
assert len(lifts) == 32
for y in itertools.product(range(20), repeat=4):
    d = phiL(y, r, pa, na) - sgn * phiR(y, r, which)
    if d:
        for t in lifts:
            o = orb(canon(tuple(y[i] + t[i] for i in range(4))))
            delta[o] = delta.get(o, 0) + d
delta = {k: c % P for k, c in delta.items() if c % P}
print("delta: orbite fini nel supporto", len(delta), "(%.0fs)" % (time.time() - t0), flush=True)
# BFS della componente: relazioni s_n dalle orbite raggiunte
from collections import deque
rels = []
relkeys = []
seenO = set(delta); q = deque(delta)
relseen = set()
while q and len(seenO) < CAP:
    o = q.popleft()
    for n in NS:
        for g in Gs:  # rappresentanti dell'orbita: serve a in orbita con B(a,n) ≡ 0 mod 4
            a = gact(g, o)
            if B(a, n) % 4:
                continue
            key = (canon(a), n)
            if key in relseen:
                continue
            relseen.add(key)
            v = srel(a, n)
            if v:
                rels.append(v)
                relkeys.append((a, n))
                for k in v:
                    if k not in seenO:
                        seenO.add(k); q.append(k)
print("orbite nella componente", len(seenO), "relazioni", len(rels), "coda aperta", len(q), "(%.0fs)" % (time.time() - t0), flush=True)
# eliminazione sparsa modulo P
piv = {}
def reduce(v):
    v = dict(v)
    while v:
        k = max(v)
        if k not in piv:
            return v, k
        c = v[k]; pr = piv[k]
        for kk, cc in pr.items():
            nv = (v.get(kk, 0) - c * cc) % P
            if nv:
                v[kk] = nv
            else:
                v.pop(kk, None)
    return v, None
indep = []
indepk = []
for i, rv in enumerate(rels):
    v, k = reduce({kk: c % P for kk, c in rv.items()})
    if k is not None:
        indep.append(rv)
        indepk.append(relkeys[i])
        inv = pow(v[k], P - 2, P)
        piv[k] = {kk: c * inv % P for kk, c in v.items()}
    if i % 20000 == 0:
        print("  ", i, "pivot", len(piv), "(%.0fs)" % (time.time() - t0), flush=True)
v, k = reduce(delta)
print("r", r, which, ": delta nello span (mod p):", not v, "| rango", len(piv), "| componente completa:", not q, "(%.0fs)" % (time.time() - t0))

# controllo esatto su Q: le relazioni indipendenti modulo p lo sono su Q; delta deve ridursi a 0 con aritmetica esatta
from fractions import Fraction as Fr
pivQ = {}
def reduceQ(v, comb):
    v = {k: Fr(c) for k, c in v.items() if c}
    comb = dict(comb)
    while v:
        k = max(v)
        if k not in pivQ:
            return v, k, comb
        c = v[k]
        pv, pc = pivQ[k]
        for kk, cc in pv.items():
            nv = v.get(kk, 0) - c * cc
            if nv:
                v[kk] = nv
            else:
                v.pop(kk, None)
        for kk, cc in pc.items():
            nv = comb.get(kk, 0) - c * cc
            if nv:
                comb[kk] = nv
            else:
                comb.pop(kk, None)
    return v, None, comb
for j, rv in enumerate(indep):
    v, k, comb = reduceQ(rv, {j: Fr(1)})
    if k is not None:
        inv = 1 / v[k]
        pivQ[k] = ({kk: c * inv for kk, c in v.items()}, {kk: c * inv for kk, c in comb.items()})
deltaZ = {}
for y in itertools.product(range(20), repeat=4):
    d = phiL(y, r, pa, na) - sgn * phiR(y, r, which)
    if d:
        for t in lifts:
            o = orb(canon(tuple(y[i] + t[i] for i in range(4))))
            deltaZ[o] = deltaZ.get(o, 0) + d
vq, kq, comb = reduceQ(deltaZ, {})
print("r", r, which, ": CONTROLLO ESATTO su Q: delta nello span:", not vq, "| rango su Q", len(pivQ), "(%.0fs)" % (time.time() - t0))
if not vq and CTRL in ('', 'zero'):
    import json
    # delta = - sum comb_j * rel_j  (reduceQ sottrae): scrivo i coefficienti c_j con delta = sum c_j rel_j
    cert = [{"a": list(indepk[j][0]), "n": list(indepk[j][1]), "c": str(-cc)} for j, cc in sorted(comb.items())]
    json.dump({"r": r, "kind": which, "relations": cert}, open("cert_r%d%s.json" % (r, which), "w"))
    print("certificato: %d relazioni con coefficiente non nullo -> cert_r%d%s.json" % (len(cert), r, which))
