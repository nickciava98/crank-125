"""k50: isometrie affini della taglia sui t-nuclei della classe |kappa| = (t^2-1)/24 mod t (dove vive il crank di GKS).
Per t = 5, 7, 11: (1) forma della taglia nelle cariche abaco c (fit esatto su nuclei, verificato), (2) reticolo L' delle
differenze di cariche con taglia nella classe, Gram, gruppo degli automorfismi con PARI qfauto, (3) elementi g(z) = Mz + b
con b intero che fissano il centro (conservano la taglia), (4) ordini e spostamento di c1 (prima coordinata di Garvan /
crank GKS, lineare in c). Domanda: esiste per t = 7 l'analogo della rotazione beta di GKS (ordine t, c1 -> c1 + cost)?"""
import itertools, subprocess, sys
from fractions import Fraction as F
import sympy as sp
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk

C1 = {5: (0, 2, -1, 1, -2), 7: (0, 5, -1, -1, 1, 1, -5), 11: ctk.GKS_R[11]}

def run(t, Nmax):
    cores = [(s, list(c)) for s, c in ctk.cores_upto(t, Nmax)]
    # taglia e r come polinomi di grado <= 2 nelle cariche c1..c_{t-1} (c0 = -somma)
    x = sp.symbols(f"x1:{t}")
    mons = [sp.Integer(1)] + list(x) + [x[i] * x[j] for i in range(t - 1) for j in range(i, t - 1)]
    import numpy as np
    fm = [sp.lambdify(x, m) for m in mons]
    A = np.array([[float(f(*c[1:])) for f in fm] for _, c in cores])
    def fit(vals):
        sol = np.linalg.lstsq(A, np.array(vals, dtype=float), rcond=None)[0]
        return sp.expand(sum(sp.Rational(round(2 * v), 2) * mons[i] for i, v in enumerate(sol)))
    sizes = [s for s, _ in cores]
    S = fit(sizes)
    fS = sp.lambdify(x, S)
    assert all(fS(*c[1:]) == s for s, c in cores), "fit taglia"
    rv = [ctk.rvec(ctk.from_abacus(c, [()] * t, t), t) for _, c in cores]
    c1vals = [sum(a * r[k] for k, a in enumerate(C1[t])) for r in rv]
    Lc1 = fit(c1vals)
    fL = sp.lambdify(x, Lc1)
    assert all((fL(*c[1:]) - v) == 0 for (s, c), v in zip(cores, c1vals)), "fit c1"
    assert sp.Poly(Lc1, *x).total_degree() <= 1, "c1 non lineare"
    res = next(k for k in range(t) if (24 * k - 1) % t == 0)
    print(f"t={t}: taglia = {S}\n  c1 = {Lc1}  (lineare); classe dei nuclei: taglia = {res} mod {t}")
    # quadratica e lineare
    G = sp.Matrix(t - 1, t - 1, lambda i, j: sp.diff(S, x[i], x[j]))
    h = sp.Matrix([sp.diff(S, x[i]).subs({v: 0 for v in x}) for i in range(t - 1)])
    # coset: c con taglia = res mod t. Reticolo L' = {z in Z^{t-1}: taglia(c0+z)-taglia(c0) = 0 mod t per ogni c0} :
    # taglia mod t e' affine in c (se la parte quadratica e' 0 mod t): verifica
    Gm = [[int(G[i, j]) for j in range(t - 1)] for i in range(t - 1)]
    quad_ok = all(Gm[i][j] % t == 0 for i in range(t - 1) for j in range(t - 1)) and all(Gm[i][i] % (2 * t) == 0 for i in range(t - 1))
    lin = [int(h[i]) % t for i in range(t - 1)]
    print("  taglia mod t affine in c:", quad_ok, "; parte lineare mod t:", lin)
    # base di L' = {z : lin.z = 0 mod t}: HNF via sympy
    rows = []
    piv = next(i for i in range(t - 1) if lin[i] % t)
    inv = pow(lin[piv], -1, t)
    for i in range(t - 1):
        v = [0] * (t - 1)
        if i == piv:
            v[i] = t
        else:
            v[i] = 1; v[piv] = (-lin[i] * inv) % t
        rows.append(v)
    B = sp.Matrix(rows).T  # colonne = base
    Gp = B.T * G * B
    gram = "[" + ";".join(",".join(str(int(Gp[i, j])) for j in range(t - 1)) for i in range(t - 1)) + "]"
    out = subprocess.run(["gp", "-q", "-f"], input=f"a=qfauto({gram});print(a[1]);print(#a[2]);for(i=1,#a[2],print(Vec(a[2][i])))\n",
                         capture_output=True, text=True).stdout.split("\n")
    order = int(out[0]); ng = int(out[1])
    gens = []
    for i in range(ng):
        v = eval(out[2 + i].replace("~", ""))
        # Vec di matrice: colonne
        gens.append(sp.Matrix(v).T if False else sp.Matrix([list(col) for col in v]).T)
    print(f"  |Aut(L')| = {order}, generatori {ng}")
    # punto base c0 nella classe e centro p in coordinate z (c = c0 + B z)
    c0 = next(c[1:] for s, c in cores if s % t == res)
    c0 = sp.Matrix(c0)
    # taglia(c0+Bz) = 1/2 z^T Gp z + (B^T (G c0 + h))^T z + cost ; centro p = -Gp^{-1} B^T(G c0 + h)
    p = -Gp.inv() * (B.T * (G * c0 + h))
    # chiusura del gruppo
    I = sp.eye(t - 1)
    key = lambda M: tuple(int(v) for v in M)
    seen = {key(I): I}; frontier = [I]
    while frontier:
        nf = []
        for M in frontier:
            for g in gens:
                N = g * M
                k = key(N)
                if k not in seen:
                    seen[k] = N; nf.append(N)
        frontier = nf
    assert len(seen) == order, (len(seen), order)
    l1 = sp.Matrix([[sp.diff(Lc1, v) for v in x]]) * B  # c1 in z: l1 z + cost
    stat = {}
    good = []
    for M in seen.values():
        b = M * p - p
        if not all(v.is_integer for v in b):
            continue
        # g(z) = M z - b? conserva la taglia se g(z) - p = M (z - p): g(z) = M z + (p - M p)
        b = p - M * p
        # ordine
        k = 1; P = M
        while P != I:
            P = M * P; k += 1
        # spostamento di c1: l1 (M z + b) - l1 z mod t costante?
        D = l1 * M - l1
        const = all(int(v) % t == 0 for v in D)
        sh = int((l1 * b)[0]) % t if const else None
        stat.setdefault((k, sh), 0); stat[(k, sh)] += 1
        if k == t and sh:
            good.append((M, b))
    print("  isometrie affini integre che conservano la taglia: (ordine, spostamento di c1 se costante) -> numero:")
    for kk in sorted(stat, key=lambda u: (u[0], str(u[1]))):
        print("   ", kk, stat[kk])
    print(f"  ordine {t} con c1 -> c1 + cost != 0: {len(good)}")
    if good:
        M, b = good[0]
        # verifica diretta su nuclei veri della classe
        Binv = B.inv(); bad = 0; cnt = 0
        for s, c in cores:
            if s % t != res:
                continue
            z = Binv * (sp.Matrix(c[1:]) - c0)
            z2 = M * z + b
            c2 = c0 + B * z2
            cc = [-sum(c2)] + list(c2)
            s2 = sum(ctk.from_abacus([int(v) for v in cc], [()] * t, t)) if True else 0
            cnt += 1
            r1 = sum(a * u for a, u in zip(C1[t], ctk.rvec(ctk.from_abacus(c, [()] * t, t), t)))
            r2 = sum(a * u for a, u in zip(C1[t], ctk.rvec(ctk.from_abacus([int(v) for v in cc], [()] * t, t), t)))
            if s2 != s or (r2 - r1) % t != int((l1 * b)[0]) % t:
                bad += 1
        print(f"  verifica su {cnt} nuclei veri della classe (taglia <= {Nmax}): violazioni {bad}")
    return good

if __name__ == "__main__":
    for t, N in [(5, 200), (7, 150), (11, 120)]:
        run(t, N)
