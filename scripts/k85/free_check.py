"""Controllo di lean-pi/Pi/Free.lean (Lemma lem:free) sulle 5-uple di partizioni vere, con la descrizione dell'articolo:
sigma_1 sposta il vettore delle molteplicità della parte più piccola (v0..v4) -> (v4,v0,..,v3), poi ruota le componenti
T_i -> T_{i+c} con l'unico c per cui sum_i i|T_i| = 0 mod 5. Su tutte le 5-uple di X con |T| <= NMAX: sigma_1 resta in X,
conserva |T| e le taglie delle parti, sigma_1^5 = id, nessun punto fisso di sigma_1^r (r = 1..4). Negativo: senza la
rotazione delle componenti sigma_1 esce da X."""
import sys, itertools
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest

def tuples(n):  # 5-tuples of partitions of total n
    for comp in itertools.product(range(n + 1), repeat=4):
        if sum(comp) <= n:
            sizes = list(comp) + [n - sum(comp)]
            for t in itertools.product(*[list(partitions(s)) for s in sizes]): yield t

def mult(T):
    sizes = sorted({x for p in T for x in p})
    return {s: [p.count(s) for p in T] for s in sizes}

def inX(T):
    M = mult(T); tot = sum(map(sum, T))
    return (all(min(v) == 0 for v in M.values()) and len(M) >= 2 and tot % 5 != 0
            and sum(i * sum(T[i]) for i in range(5)) % 5 == 0)

def from_mult(M):
    return tuple(tuple(sorted([s for s in M for _ in range(M[s][i])], reverse=True)) for i in range(5))

def sigma(T, rotate=True):
    M = mult(T); s = min(M); v = M[s]; M = dict(M); M[s] = [v[4]] + v[:4]
    T1 = from_mult(M)
    if not rotate: return T1
    tot = sum(map(sum, T1))
    c = next(c for c in range(5) if sum(i * sum(T1[(i + c) % 5]) for i in range(5)) % 5 == 0)
    return tuple(T1[(i + c) % 5] for i in range(5))

nX = bad = neg = 0
for n in range(1, NMAX + 1):
    if n % 5 == 0: continue
    for T in tuples(n):
        if not inX(T): continue
        nX += 1
        U = T; orbit = [T]
        for r in range(1, 6):
            U = sigma(U); orbit.append(U)
            if not inX(U) or sum(map(sum, U)) != n or set(mult(U)) != set(mult(T)): bad += 1
            if r < 5 and U == T: bad += 1
        if orbit[5] != T: bad += 1
        if not inX(sigma(T, rotate=False)): neg += 1
print(f"5-uple in X con |T| <= {NMAX}: {nX}; discordanze: {bad}; negativo (senza rotazione esce da X): {neg}")
print("OK" if bad == 0 and nX > 0 and neg > 0 else "FALLITO")
