"""Riga 14 / 2 / 10 — estensione di L14-lin alla classe NON LINEARE
"qualunque funzione g di <=k delle 9 coordinate di carica di profondita' 1".

Una statistica f = g(x_{i_1},...,x_{i_k}) e' equidistribuita mod 5 dentro ogni cella di
Garvan  <=>  esiste una colorazione g: (Z/5)^k -> Z/5 dei 5^k valori delle coordinate
scelte tale che, in OGNI cella C, la somma dei pesi marginali M_C[y] sui 5^k valori y con
g(y)=v sia |C|/5, per ogni colore v.  (5 colori, ogni cella = 5*|C|/5: colorazione
bilanciata in peso su tutte le 25 celle contemporaneamente.)

M_C[y] = numero di partizioni nella cella C il cui vettore di coordinate scelte vale y.
Si ricava esatto da H (enum completa a n=74). Il test di feasibility e' un DFS esaustivo
con pruning per capacita' residua: "infeasible" = DIMOSTRAZIONE che nessuna g di quella
classe e' within-cell equidistribuita (esatto, interi, nessun campionamento).

Uso: k41_coords.py H74.bin k            (k = numero di coordinate, 1..3)
"""
import numpy as np, sys, itertools, time

POW9 = 5**9
path = sys.argv[1]
k = int(sys.argv[2])
H = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.int64)
cellsz = int(H[0].sum())
assert all(int(H[C].sum()) == cellsz for C in range(25)), "celle non uguali"
q = cellsz // 5
assert cellsz % 5 == 0
labels = ["c1","c2","c3","c4","m0","m1","m2","m3","m4"]

# cifre: dig[x,k], d0=c1 ... d8=m4
dig = np.zeros((POW9, 9), dtype=np.int64)
tmp = np.arange(POW9)
for p in range(8, -1, -1):
    dig[:, p] = tmp % 5; tmp //= 5

NY = 5 ** k
sys.setrecursionlimit(10000)

def feasible(M):
    """M: (25, NY) pesi marginali interi. Esiste g:[NY]->{0..4} con, per ogni cella,
    somma per colore == q?  DFS esaustivo con pruning. Ritorna (bool, g o None)."""
    target = q
    # ordina gli item per varianza decrescente (piu' vincolanti prima)
    order = sorted(range(NY), key=lambda y: -float(M[:, y].var()))
    colsum = np.zeros((25, 5), dtype=np.int64)       # somma corrente per cella,colore
    remaining = M[:, order].sum(1)                     # peso non ancora assegnato per cella (tot)
    # prefissi di peso residuo lungo 'order'
    suff = np.zeros((25, NY + 1), dtype=np.int64)
    for t in range(NY - 1, -1, -1):
        suff[:, t] = suff[:, t + 1] + M[:, order[t]]
    g = [0] * NY
    nodes = [0]
    CAP = 60_000_000

    def dfs(t):
        nodes[0] += 1
        if nodes[0] > CAP:
            raise TimeoutError
        if t == NY:
            return all(colsum[C, v] == target for C in range(25) for v in range(5))
        y = order[t]
        wy = M[:, y]                 # (25,) peso dell'item y in ogni cella
        rem = suff[:, t + 1]         # peso ancora disponibile dopo y
        for v in range(5):
            # prova colore v
            ok = True
            for C in range(25):
                nv = colsum[C, v] + wy[C]
                if nv > target:
                    ok = False; break
                # pruning: ogni colore deve poter raggiungere target col residuo
                # (condizione necessaria debole, controllo completo a fine ramo)
            if not ok:
                continue
            colsum[:, v] += wy
            # pruning forte: per ogni cella, il colore corrente e gli altri devono
            # restare raggiungibili: deficit totale <= residuo totale (sempre vero) e
            # nessun colore gia' oltre target (garantito sopra).
            # pruning aggiuntivo: colore v non deve superare, gia' controllato.
            g[y] = v
            if dfs(t + 1):
                return True
            colsum[:, v] -= wy
        return False

    try:
        ok = dfs(0)
    except TimeoutError:
        return (None, nodes[0])
    return (ok, nodes[0])

print(f"n: cella={cellsz}, q={q}; classe = funzioni di {k} coordinate su 9 (5^{k}={NY} valori)")
combos = list(itertools.combinations(range(9), k))
print(f"{len(combos)} sottoinsiemi di coordinate da testare\n")
t0 = time.time()
any_feasible = False
undecided = []
for coords in combos:
    # marginale M_C[y], y in base 5 sulle coordinate scelte
    key = np.zeros(POW9, dtype=np.int64)
    for p in coords:
        key = key * 5 + dig[:, p]
    M = np.zeros((25, NY), dtype=np.int64)
    for C in range(25):
        M[C] = np.bincount(key, weights=H[C], minlength=NY).astype(np.int64)
    res, nodes = feasible(M)
    name = "(" + ",".join(labels[p] for p in coords) + ")"
    if res is None:
        undecided.append(coords)
        print(f"{name:20s} UNDECIDED (node cap, {nodes} nodi)")
    elif res:
        any_feasible = True
        print(f"{name:20s} *** FEASIBLE: esiste g within-cell equidist ({nodes} nodi) ***")
    else:
        print(f"{name:20s} infeasible ({nodes} nodi)")

print(f"\ntempo {time.time()-t0:.0f}s")
if any_feasible:
    print("ATTENZIONE: trovata una funzione within-cell equidistribuita -> candidata terza coordinata, verificare!")
elif undecided:
    print(f"non concluso su {len(undecided)} sottoinsiemi (cap nodi): riportare come parziale, NON come esaurito")
else:
    print(f"ESAURITO: nessuna funzione di {k} coordinate di profondita' 1 e' within-cell equidistribuita (esatto, n=74)")
