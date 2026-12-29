"""k53 (kstabc: vincoli arbitrari, righe 'a,b,c;...' = funzionali sum_j r_j l_j mod 5): come kiso.py ma senza chiudere il gruppo: la traslazione (I - M) q e' intera sse M fissa q modulo Z^D.
Per ogni classe: orbita di q mod Z^D sotto Aut(L) (BFS sui generatori di qfauto), stabilizzatore di ordine
|Aut| / |orbita|. Se 5 non divide l'ordine dello stabilizzatore non c'e' nessuna mossa di ordine 5 (Cauchy).
Altrimenti generatori di Schreier dello stabilizzatore, chiusura (piccola) e ricerca di f come in kiso.py."""
import itertools, subprocess, sys, json
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import GF
from sympy.matrices.normalforms import hermite_normal_form
nb = int(sys.argv[1]); CON = [[int(a) for a in r.split(",")] for r in sys.argv[2].split(";")]; W = None
tag = sys.argv[3] if len(sys.argv) > 3 else f"{nb}_{sys.argv[2]}"
D = 4 * nb
def Qc(c): return Fr(5, 2) * sum(v * v for v in c) + sum(i * v for i, v in enumerate(c))
def Qx(x): return sum(Qc([-sum(x[4*j:4*j+4])] + list(x[4*j:4*j+4])) for j in range(nb))
E = np.eye(D, dtype=np.int64)
lj = np.zeros((nb, D), dtype=np.int64)
for j in range(nb):
    for i in range(4): lj[j, 4*j + i] = i + 1
rows = [sum(r[j] * lj[j] for j in range(nb)) % 5 for r in CON]
ns = DomainMatrix.from_Matrix(sp.Matrix(np.array(rows).tolist())).convert_to(GF(5)).nullspace().to_Matrix()
gensL = [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)] + [list(5 * E[i]) for i in range(D)]
Bs = hermite_normal_form(sp.Matrix(gensL).T); idx = abs(Bs.det()); Binv = Bs.inv()
Gm = sp.Matrix([[sp.Rational(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)])
Gp = Bs.T * Gm * Bs
gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]"
out = subprocess.run(["gp", "-q", "-f", "-D", "parisizemax=4000000000"], input=f"G={gram};U=qflllgram(G);a=qfauto(U~*G*U);print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(U*a[2][i]*U^-1)))\n",
                     capture_output=True, text=True).stdout.split("\n")
order = int(out[0]); ng = int(out[1])
gens = [np.array(eval(out[2 + i].replace("~", "")), dtype=np.int64).T for i in range(ng)]
print(f"nb={nb} pesi={W} indice {idx}: |Aut(L)| = {order} = {sp.factorint(order)}, generatori {ng}", flush=True)
h = sp.Matrix([sp.Rational(Qx(E[i]) - Qx(-E[i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
I = np.eye(D, dtype=np.int64)
Ls = sp.Matrix(lj.tolist())
def ordr(M):
    k = 1; P = M.copy()
    while not (P == I).all(): P = M @ P; k += 1
    return k
XCLS = {tuple(sum(r[j] * l[j] for j in range(nb)) % 5 for r in CON) for l in itertools.product(range(4), repeat=nb)}
seen_cls = set(); report = {}
FILT = sys.argv[4] if len(sys.argv) > 4 else "all"
def keep(c):
    if FILT == "r5": return c[0] != 0 and c[1] == 0
    if FILT == "kp": return c[0] != 4
    if FILT == "kp5": return c[0] != 4 and c[1] == (4 - c[0]) % 5 and c[2] == 0
    return True
for l in itertools.product(range(5), repeat=nb):
    cls = tuple(sum(r[j] * l[j] for j in range(nb)) % 5 for r in CON)
    if cls in seen_cls: continue
    seen_cls.add(cls)
    if not keep(cls): continue
    xc = np.zeros(D, dtype=np.int64)
    for j in range(nb): xc[4*j] = l[j]
    q = Binv * (p0 - sp.Matrix(xc.tolist()))
    den = int(sp.ilcm(*[sp.fraction(v)[1] for v in q]))
    qn = np.array([int(v * den) % den for v in q], dtype=np.int64)
    # prima passata: solo la taglia dell'orbita, BFS vettorizzata (niente rappresentanti)
    key = lambda v: v.tobytes()
    seen = {qn.astype(np.int16).tobytes()}; F = qn[None, :]
    while len(F):
        nxt = []
        for g in gens:
            Wm = (F @ g.T) % den
            for row in Wm.astype(np.int16):
                k = row.tobytes()
                if k not in seen: seen.add(k); nxt.append(row)
        F = np.array(nxt, dtype=np.int64).reshape(-1, D)
    o = len(seen); st = order // o; del seen
    orb = None
    if st % 5 == 0 and cls in XCLS:
        # BFS con rappresentanti di laterale (parola -> matrice) per Schreier, solo dove serve
        orb = {key(qn): I}; fr = [qn]
        while fr:
            nf = []
            for v in fr:
                T = orb[key(v)]
                for g in gens:
                    w = (g @ v) % den; k = key(w)
                    if k not in orb: orb[k] = g @ T; nf.append(w)
            fr = nf
        assert len(orb) == o
    line = f"classe {cls}: orbita del centro {o}, stabilizzatore di ordine {st} = {sp.factorint(st)}"
    good = []
    if st % 5 == 0 and cls not in XCLS: line += "; nessun nodo di X': Schreier saltato"
    if st % 5 == 0 and cls in XCLS:
        # generatori di Schreier: T_{g v}^{-1} g T_v
        Tinv = {}
        sg = []; sgk = set()
        for kv, T in orb.items():
            v = np.frombuffer(kv, dtype=np.int64)
            for g in gens:
                w = (g @ v) % den; T2 = orb[key(w)]
                S = np.rint(np.linalg.inv(T2) @ g @ T).astype(np.int64)
                if not (S == I).all() and S.tobytes() not in sgk: sgk.add(S.tobytes()); sg.append(S)
            if len(sg) > 60: break
        H = {I.tobytes(): I}; fr = [I]
        while fr and len(H) <= st:
            nf = []
            for M in fr:
                for g in sg:
                    N_ = g @ M; k = N_.tobytes()
                    if k not in H: H[k] = N_; nf.append(N_)
            fr = nf
        line += f"; sottogruppo generato {len(H)}"
        for M in H.values():
            if ordr(M) != 5: continue
            b = (sp.eye(D) - sp.Matrix(M.tolist())) * q
            if any(not x.is_integer for x in b): continue
            bi = [int(x) for x in b]
            A = sp.Matrix(((M - I) % 5).T.tolist())
            n_ = DomainMatrix.from_Matrix(A).convert_to(GF(5)).nullspace().to_Matrix()
            fs = [[int(v) % 5 for v in n_.row(i)] for i in range(n_.rows)]
            f = next((f for f in fs if sum(f[k] * bi[k] for k in range(D)) % 5), None)
            if f is not None: good.append({"M": M.tolist(), "b": bi, "f": f})
        line += f"; ordine 5 con f: {len(good)}"
    report[str(cls)] = {"rapp": list(l), "orbita": o, "stab": st, "good": good[:4]}
    print(line, flush=True)
json.dump(report, open(f"k55/vint_{tag}.json", "w"))
