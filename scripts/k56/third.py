"""k56: terza coordinata sulle celle del crank (GKS, b.m) del Teorema M (famiglia T_f, dichiarata).
Modello disaccoppiato: per n = 5N + 4, lambda <-> (classe GKS a, kappa' 5-nucleo, Q 5-upla) con |kappa'| + |Q| = N
(theta di GKS / Garvan 2001 §3.1). Una statistica s(kappa', Q) e' uniforme mod 5 su P_n sse lo e' su
Y_N = {(kappa', Q) : |kappa'| + |Q| = N}, e (GKS, L1, L2) e' un crank mod 125 sse ogni combinazione non nulla di L1, L2
e' uniforme su Y_N.
Statistiche del tipo s = delta*h(kappa') + sum_i (beta_i |Q_i| + alpha_i f(Q_i)) mod 5, con h = crank di GKS del nucleo
kappa' e f una statistica fissata della singola partizione. Funzione generatrice a prodotto:
  sum_{Y_N} w^s = [x^N] C_delta(x) prod_i F(w^{beta_i} x; alpha_i),  F(x; a) = sum_lambda x^|lambda| w^{a f(lambda)},
quindi la legge dipende da delta e dal multinsieme delle coppie (beta_i, alpha_i). Fase 1: tutti i (delta, multinsieme)
uniformi ai bersagli N = 14, 19, 24 (n = 74, 99, 124). Fase 2: piani {L1, L2} con ogni combinazione non nulla buona
(come disposizioni: la somma si fa componente per componente). Uso: third.py f   (f in crank, rank, len, lam1, gks, m2)"""
import sys, itertools
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/toolkit"))
import ctk
FNAME = sys.argv[1]
NS = [14, 19, 24]
D = max(NS)
B_M = (1, 1, 2, 2, 4)  # per f = m2: statistica del Teorema M applicata al componente (quoziente del componente)


def fstat(lam):
    lam = list(lam)
    if FNAME == "crank":
        return ctk.ag_crank(lam)
    if FNAME == "rank":
        return ctk.rank(lam)
    if FNAME == "len":
        return len(lam)
    if FNAME == "lam1":
        return lam[0] if lam else 0
    if FNAME == "gks":
        return ctk.gks_crank(lam, 5)
    if FNAME == "m2":
        return sum(b * s for b, s in zip(B_M, ctk.quotient_sizes(lam, 5)))
    raise SystemExit("f sconosciuta")


# tabella T[m][r] = #{lambda |- m : f = r mod 5}
T = np.zeros((D + 1, 5), np.int64)
for m in range(D + 1):
    for lam in ctk.parts(m):
        T[m, fstat(lam) % 5] += 1
# nuclei: K[s][r] = #{5-nuclei di taglia s : crank GKS = r}
K = np.zeros((D + 1, 5), np.int64)
for s, c in ctk.cores_upto(5, D):
    lam = ctk.from_abacus(list(c), [()] * 5, 5)
    K[s, ctk.gks_crank(list(lam), 5) % 5] += 1
assert K.sum() == len(ctk.cores_upto(5, D))


def twist(table, a, beta):
    """serie in x con coefficienti in Z[y]/(y^5-1): sum_m x^m y^{beta m} sum_r table[m][r] y^{a r}"""
    S = np.zeros((D + 1, 5), np.int64)
    for m in range(D + 1):
        for r in range(5):
            S[m, (beta * m + a * r) % 5] += table[m, r]
    return S


def mul(A, B):
    C = np.zeros((D + 1, 5), np.int64)
    for u in range(5):
        for v in range(5):
            C[:, (u + v) % 5] += np.convolve(A[:, u], B[:, v])[:D + 1]
    return C


FS = {(beta, a): twist(T, a, beta) for beta in range(5) for a in range(5)}
CS = {d: twist(K, d, 0) for d in range(5)}


def good_law(prodQ, d):
    G = mul(CS[d], prodQ)
    return all(len(set(G[N].tolist())) == 1 for N in NS)


vals = [(beta, a) for beta in range(5) for a in range(5)]
good = set()
cnt = 0
# multinsiemi di 5 coppie: prodotti parziali in profondita' per riusare
def rec(start, k, prod, ms):
    global cnt
    if k == 5:
        for d in range(5):
            if ms == ((0, 0),) * 5 and d == 0:
                continue
            cnt += 1
            if good_law(prod, d):
                good.add((d, ms))
        return
    for idx in range(start, len(vals)):
        v = vals[idx]
        rec(idx, k + 1, mul(prod, FS[v]) if prod is not None else FS[v], ms + (v,))


rec(0, 0, None, ())
print(f"f = {FNAME}: (delta, multinsieme) provati {cnt}, uniformi ai bersagli N = {NS}: {len(good)}", flush=True)
pure_alpha = [g for g in good if all(a == 0 for _, a in g[1]) and g[0] == 0]
print("  di cui con alpha = 0 e delta = 0 (solo taglie, Teorema M):", len(pure_alpha))
with_f = [g for g in good if any(a != 0 for _, a in g[1]) or g[0] != 0]
print("  con f o h presenti:", len(with_f), sorted(with_f)[:15])
# periodicita': le buone ai bersagli lo sono anche ai non bersagli N = 4, 9 (dove 25 non divide |Y_N|)?
def prodms(ms):
    P = None
    for v in ms:
        P = FS[v] if P is None else mul(P, FS[v])
    return P


def good_at(prodQ, d, Ns):
    G = mul(CS[d], prodQ)
    return all(len(set(G[N].tolist())) == 1 for N in Ns)


per = sum(1 for d, ms in good if good_at(prodms(ms), d, [4, 9]))
print(f"  buone anche a N = 4 e 9 (non bersagli): {per} su {len(good)}", flush=True)
if per == len(good):
    print("  nessun piano: ogni statistica buona ai bersagli lo e' anche a N = 4, dove 25 non divide |Y_4| = 315 "
          "(ostruzione di periodicita', dimostrata); ricerca dei piani non necessaria")
    raise SystemExit(0)
# fase 2: piani. Vettori = (delta, disposizione di 5 coppie). Buono sse (delta, multinsieme ordinato) in good.
def is_good(d, arr):
    if d == 0 and all(v == (0, 0) for v in arr):
        return False
    return (d, tuple(sorted(arr))) in good


goodms = sorted(good)
arrs = set()
for d, ms in goodms:
    for perm in set(itertools.permutations(ms)):
        arrs.add((d, perm))
print("  disposizioni buone:", len(arrs), flush=True)
# normalizza per scalare: primo coefficiente non nullo = 1
def scale(v, k):
    d, arr = v
    return ((k * d) % 5, tuple(((k * b) % 5, (k * a) % 5) for b, a in arr))


def add(v, w):
    return ((v[0] + w[0]) % 5, tuple(((x[0] + y[0]) % 5, (x[1] + y[1]) % 5) for x, y in zip(v[1], w[1])))


# il piano e' invariante per permutazione simultanea dei componenti: il primo vettore v si prende canonico
# (disposizione ordinata del suo multinsieme), il secondo w scorre tutte le disposizioni buone.
arrl = sorted(arrs)
planes = 0
found = []
for d, ms in goodms:
    v = (d, ms)
    for w in arrl:
        if w in (v, scale(v, 2), scale(v, 3), scale(v, 4)):
            continue
        if all(is_good(*add(v, scale(w, c))) for c in range(1, 5)):
            planes += 1
            if len(found) < 5:
                found.append((v, w))
print(f"  piani (v canonico, w qualunque) con ogni combinazione buona: {planes}")
for v, w in found:
    print("   ", v, w)
