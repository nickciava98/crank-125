"""k51 (variante MIX: i pezzi |k'| = 0..3 mescolati; laterale di indice 25 {totale = 4, mu' = 0}; un elemento utile deve
anche lasciare fisso il pezzo escluso |k'| = 4). Terminale di A_0: 6-uple di 5-nuclei (k', rho_0..rho_4), coordinate x in Z^24 (4 cariche per nucleo).
Condizioni lineari mod 5 (l = sum_{i=1}^4 i c_i = taglia mod 5 di un nucleo): l(k') = r (pezzo), sum_i l(rho_i) = 4 - r,
sum_i i l(rho_i) = 0. Laterale di un sottoreticolo L'' di indice 125. Cerchiamo g(z) = Mz + b, M in Aut(L'', forma
della taglia totale), b = p - Mp intero, di ordine 5, con un funzionale f mod 5 tale che f M = f e f(b) != 0.
Aut con qfauto; poi campionamento casuale di parole nei generatori, potenze di ordine 5."""
import itertools, subprocess, sys, random
import numpy as np
from fractions import Fraction as Fr
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import GF
r = int(sys.argv[1]); trials = int(sys.argv[2])
K = 6; D = 4 * K
def Qc(c): return Fr(5, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))
def Qx(x): return sum(Qc([-sum(x[4 * k:4 * k + 4])] + list(x[4 * k:4 * k + 4])) for k in range(K))
E = np.eye(D, dtype=np.int64)
G = np.array([[int(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)], dtype=np.int64)
l = np.array([1, 2, 3, 4])
rows = [np.concatenate([l] * 6),
        np.concatenate([np.zeros(4, np.int64)] + [i * l for i in range(5)])]
Lmat = np.array(rows) % 5
# base di L'' = {z: Lmat z = 0 mod 5}: nucleo mod 5 sollevato + 5 Z^D, poi HNF via PARI
gp_in = "L=" + "[" + ";".join(",".join(str(v) for v in row) for row in Lmat) + "];" \
        "K=matkermod(L,5); B=mathnf(concat(lift(K),5*matid(%d))); print(Vec(B));" % D
out = subprocess.run(["gp", "-q", "-f"], input=gp_in + "\n", capture_output=True, text=True).stdout.strip()
B = np.array(eval(out.replace("~", "")), dtype=np.int64).T
assert B.shape == (D, D) and round(abs(np.linalg.det(B.astype(float)))) == 25, B.shape
Gp = B.T @ G @ B
gram = "[" + ";".join(",".join(str(int(v)) for v in row) for row in Gp) + "]"
out = subprocess.run(["gp", "-q", "-f", "-s", "2000000000"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                     capture_output=True, text=True, timeout=3000).stdout.split("\n")
order = int(out[0]); ng = int(out[1])
gens = [np.array(eval(out[2 + i].replace("~", "")), dtype=np.int64).T for i in range(ng)]
print(f"r={r}: |Aut(L'')| = {order} (= 2^{sp.multiplicity(2, order)} 3^{sp.multiplicity(3, order)} 5^{sp.multiplicity(5, order)} ...), generatori {ng}", flush=True)
# punto base: x0 con l(k') = r, sum l(rho) = 4 - r, sum i l(rho_i) = 0
def lin_of(x): return (Lmat @ x) % 5
x0 = None
for cand in itertools.product(range(5), repeat=3):
    x = np.zeros(D, np.int64); x[0] = r  # l(k') = r  (c_1 = r)
    x[4] = cand[0]; x[8] = cand[1]; x[12] = cand[2]
    v = lin_of(x)
    if v[0] == 4 and v[1] == 0: x0 = x; break
assert x0 is not None
Gs = sp.Matrix(Gp.tolist()); Bs = sp.Matrix(B.tolist())
grad0 = sp.Matrix([sp.Rational(Qx(x0 + E[i]) - Qx(x0 - E[i])) / 2 for i in range(D)])
p = -Gs.inv() * (Bs.T * grad0)
den = int(sp.ilcm(*[sp.fraction(v)[1] for v in p])); pn = np.array([int(v * den) for v in p], dtype=object)
I = np.eye(D, dtype=np.int64)
def order_of(M, cap=200):
    P = M.copy()
    for k in range(1, cap + 1):
        if (P == I).all(): return k
        P = M @ P
    return None
random.seed(1); found = 0; tested = 0; aff = 0
for _ in range(trials):
    M = I.copy()
    for _ in range(random.randint(3, 25)): M = random.choice(gens) @ M
    k = order_of(M)
    if not k or k % 5: continue
    M5 = np.linalg.matrix_power(M, k // 5)
    tested += 1
    bn = pn - M5.astype(object).dot(pn)
    if any(int(v) % den for v in bn): continue
    aff += 1
    b = np.array([int(v) // den for v in bn], dtype=np.int64)
    dm = DomainMatrix.from_Matrix(sp.Matrix(((M5 - I) % 5).T.tolist())).convert_to(GF(5))
    ns = dm.nullspace().to_Matrix()
    fs = [[int(v) for v in ns.row(i)] for i in range(ns.rows)]
    if any(int(np.dot(f, b)) % 5 for f in fs):
        found += 1
        if found == 1:
            f = next(f for f in fs if int(np.dot(f, b)) % 5)
            np.save(f"k51/a0_isom_mix_good.npy", np.concatenate([M5.reshape(-1), b, np.array(f), B.reshape(-1), x0]))
            print("TROVATO: ordine 5, f =", f, flush=True)
print(f"r={r}: parole {trials}, elementi di ordine 5 provati {tested}, con traslazione intera {aff}, con statistica lineare {found}")

# --- stabilizzatore del centro mod L'': orbita di p mod Z^D sotto Aut (BFS), generatori di Schreier, poi 5-elementi
if len(sys.argv) > 3:
    cap = int(sys.argv[3])
    pv = tuple(int(v) % den for v in pn)
    def act(M, v):
        return tuple(int(x) % den for x in M.astype(object).dot(np.array(v, dtype=object)))
    orb = {pv: I}; fr = [pv]
    while fr and len(orb) <= cap:
        nf = []
        for v in fr:
            for g in gens:
                w = act(g, v)
                if w not in orb: orb[w] = g @ orb[v]; nf.append(w)
        fr = nf
    print(f"r={r}: orbita del centro mod L'': {len(orb)}{' (troncata)' if fr else ''}; |S| = |Aut|/orbita = {order / len(orb) if not fr else '?'}", flush=True)
    if not fr and order % 5 == 0 and (order // len(orb)) % 5 == 0:
        inv = lambda M: np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
        sch = []
        for v, tv in orb.items():
            for g in gens:
                w = act(g, v); s_ = inv(orb[w]) @ g @ tv
                if not (s_ == I).all(): sch.append(s_)
        print(f"generatori di Schreier: {len(sch)}", flush=True)
        random.seed(2); cnt5 = 0; good = 0
        for _ in range(trials):
            M = I.copy()
            for _ in range(random.randint(3, 30)): M = random.choice(sch) @ M
            k = order_of(M)
            if not k or k % 5: continue
            M5 = np.linalg.matrix_power(M, k // 5); cnt5 += 1
            bn = pn - M5.astype(object).dot(pn)
            assert not any(int(v) % den for v in bn)
            b = np.array([int(v) // den for v in bn], dtype=np.int64)
            dm = DomainMatrix.from_Matrix(sp.Matrix(((M5 - I) % 5).T.tolist())).convert_to(GF(5))
            ns = dm.nullspace().to_Matrix()
            fs = [[int(v) for v in ns.row(i)] for i in range(ns.rows)]
            if any(int(np.dot(f, b)) % 5 for f in fs):
                good += 1
                if good == 1:
                    f = next(f for f in fs if int(np.dot(f, b)) % 5)
                    np.save(f"k51/a0_isom_mix_good.npy", np.concatenate([M5.reshape(-1), b, np.array(f), B.reshape(-1), x0]))
                    print("TROVATO in S: ordine 5, f =", f, flush=True)
        print(f"in S: elementi di ordine 5 campionati {cnt5}, con statistica lineare {good}")
