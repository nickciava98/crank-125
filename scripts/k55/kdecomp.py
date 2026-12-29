"""k55: (1) i 64 reticoli L_W di kblock.py (un 5-nucleo, congruenze mod 5 che contengono la taglia) sono indecomponibili?
L = L1 ⊥ L2 sse esiste un'involuzione M in Aut(L), M != +-1, con L = (L ∩ E+) ⊕ (L ∩ E-) (allora M = +1 su L1, -1 su L2).
Per ogni W: Aut(L_W) da qfauto, chiusura del gruppo, test su ogni involuzione ((1 + M)/2 intera su L).
(2) Orbite dei 5-nuclei di residuo <= 3 (taglia <= 30) sotto Gamma_W = {z -> M(z - p0) + p0 : M in Aut(L_W)}, ristrette ai
punti interi: se nessuna ha taglia multipla di 5, la Proposizione A0-perm vale anche con pezzi = laterali di (L_W)^6.
(3) Certificato indipendente dalla taglia: per ogni classe intera x + L_W di residuo <= 3, il numero di classi intere nella
sua Gamma_W-orbita (azione su Q^4 / L_W). Con lo stabilizzatore della classe (Lemma K1, ordine primo con 5), |orbita intera
di un nucleo| = (classi intere nell'orbita) x (taglia di un'orbita dello stabilizzatore): prima con 5 se lo e' il primo
fattore."""
import itertools, subprocess
import sympy as sp
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import GF
from sympy.matrices.normalforms import hermite_normal_form
exec(open("k55/kblock.py").read().split("Gm = sp.Matrix")[0].split('"""', 2)[2])
Gm = sp.Matrix([[sp.Rational(Qx(E[i] + E[j]) - Qx(E[i]) - Qx(E[j])) for j in range(D)] for i in range(D)])
dec = []; BAD5 = []; CL5 = []
import sys
from collections import Counter
sys.path.insert(0, '../toolkit')
import ctk
cores = [tuple(c) for sz, c in ctk.cores_upto(5, 30) if sz % 5 != 4]
h = sp.Matrix([sp.Rational(Qx(E[i]) - Qx(-E[i])) / 2 for i in range(D)])
p0 = -Gm.inv() * h
for W in Ws:
    ns = DomainMatrix.from_Matrix(sp.Matrix([list(r) for r in W])).convert_to(GF(5)).nullspace().to_Matrix()
    gensL = [[int(v) % 5 for v in ns.row(i)] for i in range(ns.rows)] + [list(5 * E[i]) for i in range(D)]
    Bs = hermite_normal_form(sp.Matrix(gensL).T)
    Gp = Bs.T * Gm * Bs
    gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(D)) for i in range(D)) + "]"
    out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                         capture_output=True, text=True).stdout.split("\n")
    order = int(out[0]); ng = int(out[1])
    gens = [sp.Matrix(eval(out[2 + i].replace("~", ""))).T for i in range(ng)]
    grp = {tuple(sp.eye(D)): sp.eye(D)}; fr = [sp.eye(D)]
    while fr:
        nf = []
        for M in fr:
            for g in gens:
                N_ = g * M
                if tuple(N_) not in grp: grp[tuple(N_)] = N_; nf.append(N_)
        fr = nf
    assert len(grp) == order
    detL = Gp.det(); split = None
    for M in grp.values():
        if M * M != sp.eye(D) or M == sp.eye(D) or M == -sp.eye(D): continue
        Ep = (M - sp.eye(D)).nullspace(); Em = (M + sp.eye(D)).nullspace()
        # proiezioni intere: x in L si scrive x = x+ + x-, con x+- = (x +- Mx)/2; L = (L∩E+) ⊕ (L∩E-) sse (1+M)/2 manda L in L
        Hp = (sp.eye(D) + M) / 2
        if all(v.is_integer for v in Hp):
            split = (len(Ep), len(Em)); break
    if split: dec.append((W, split, order))
    Mx = [Bs * M * Bs.inv() for M in grp.values()]
    osz = Counter(); seen = set()
    for c in cores:
        if c in seen: continue
        O = set()
        for M in Mx:
            y = M * (sp.Matrix(c[1:]) - p0) + p0
            if all(v.is_integer for v in y): O.add((-sum(int(v) for v in y),) + tuple(int(v) for v in y))
        seen |= O; osz[len(O)] += 1
    bad5 = sum(k for n, k in osz.items() if n % 5 == 0); BAD5.append(bad5)
    Binv = Bs.inv(); ncl = Counter(); seenc = set()
    def ckey(y): return tuple(int(v) % 5 if False else v for v in (Binv * y).applyfunc(lambda t: t - sp.floor(t)))
    reps = {}
    for x in itertools.product(range(5), repeat=D):
        if sum((i + 1) * a for i, a in enumerate(x)) % 5 == 4: continue
        reps.setdefault(ckey(sp.Matrix(x)), sp.Matrix(x))
    for k0, x in reps.items():
        if k0 in seenc: continue
        imgs = set()
        for M in Mx:
            y = M * (x - p0) + p0
            if all(v.is_integer for v in y): imgs.add(ckey(y))
        seenc |= imgs; ncl[len(imgs)] += 1
    CL5.append(sum(k for n, k in ncl.items() if n % 5 == 0))
    print(f"W = {W}: |Aut| = {order}, decomponibile: {split}, taglie delle orbite {sorted(osz.items())}, multiple di 5: {bad5}; classi intere per orbita {sorted(ncl.items())}", flush=True)
print(f"\nreticoli L_W decomponibili: {len(dec)} su {len(Ws)}; W con orbite di taglia multipla di 5: {sum(1 for b in BAD5 if b)}; W con un numero di classi intere per orbita multiplo di 5: {sum(1 for b in CL5 if b)}")
for d in dec: print(d)
