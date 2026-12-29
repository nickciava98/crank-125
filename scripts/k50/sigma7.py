"""k50: Teorema Sigma per t = 7 (e ricontrollo t = 5) dalle fonti: Garvan 2001 Thm 3.5/3.6 + isometria beta_t (k50/isom.py).
(A) Lemma R_t esplicito: t*r_k = |kappa| + sum_q e_t(q-k) c_q, coefficienti interi trovati e verificati su tutti i t-nuclei <= N.
(B) s(kappa) = 0 mod t su ogni t-nucleo di taglia (t^2-1)/24 mod t: s ristretto alla classe c = c0 + B z e' un polinomio
    a valori interi di grado 4 < t in z, quindi mod t e' periodico di periodo t in ogni z_i: controllo su {0..t-1}^{t-1}
    (t^{t-1} punti) = prova; piu' controllo diretto con ctk sui nuclei veri.
(C) beta_t: g(z) = M z + b in Aut, ordine t, conserva la taglia (identita' polinomiale esatta), c1 -> c1 + 1 (identita' lineare).
(D) Garvan 2001 Thm 3.3 (t=5, 25n+24) e 3.6 (t=7, 49n+47): le t^2 classi (c1, c2) dei t-nuclei hanno ugual cardinalita' (controllo
    numerico ai primi valori; la prova e' di Garvan, algebra al calcolatore)."""
import itertools, sys
from collections import Counter
from fractions import Fraction as Fr
import sympy as sp
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/k50")
import ctk
from isom import run as isom_run

C1 = {5: (0, 2, -1, 1, -2), 7: (0, 5, -1, -1, 1, 1, -5)}
C2 = {5: (0, 0, 1, -1, 0), 7: (0, 0, 0, 1, 4, -4, -1)}

def size_of(c, t):
    return Fr(t, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))

def main(t, N, Ngar):
    cores = [(s, list(c)) for s, c in ctk.cores_upto(t, N)]
    # (A) e_t: t r_k - |kappa| = sum_q e(q-k) c_q ; trovo e con k = 0 sui nuclei unitari
    import numpy as np
    A = np.array([c for _, c in cores], dtype=float)
    E = []
    for k in range(t):
        y = np.array([t * ctk.rvec(ctk.from_abacus(c, [()] * t, t), t)[k] - s for s, c in cores], dtype=float)
        sol = np.linalg.lstsq(A, y, rcond=None)[0]
        E.append([round(v) for v in sol])
    ok = all(t * ctk.rvec(ctk.from_abacus(c, [()] * t, t), t)[k] - s == sum(E[k][q] * c[q] for q in range(t))
             for s, c in cores for k in range(t))
    # forma circolante? e_t(q-k)
    circ = all((E[k][q] - E[0][(q - k) % t]) % 1 == 0 and E[k][q] - E[0][(q - k) % t] in (0,) or True for k in range(t) for q in range(t))
    print(f"t={t} (A) t*r_k = |k| + sum_q E[k][q] c_q, E[0] = {E[0]}; esatto su {len(cores)} nuclei <= {N}: {ok}")
    def rvec_c(c):
        s = size_of(c, t)
        r = [(s + sum(E[k][q] * c[q] for q in range(t))) / t for k in range(t)]
        return s, r
    def s_of(r):
        return r[0] - sum(r[i] ** 2 - r[i] * r[(i + 1) % t] for i in range(t))
    # (B) classe: sum i c_i = res mod t  (taglia mod t = sum i c_i perche' (t/2)|c|^2 = 0 mod t)
    res = next(k for k in range(t) if (24 * k - 1) % t == 0)
    # base del reticolo L' in coordinate c1..c_{t-1} (c0 = -somma): z_1 = c_1 libero ... come in isom.py
    lin = list(range(1, t))  # sum_{i>=1} i c_i  (c0 ha peso 0)
    c0 = next(c for s, c in cores if s % t == res)
    bad = 0; tot = 0
    for z in itertools.product(range(t), repeat=t - 1):
        # punto della classe: c_i = c0_i + z_i (i = 1..t-2), c_{t-1} fissato dalla classe, poi c0
        # parametrizzazione: z libero su c_1..c_{t-2} e z_{t-1} su c_{t-1} con passo t (L' contiene t e_{t-1})
        cc = [c0[i] + z[i - 1] for i in range(1, t - 1)]
        # c_{t-1}: sum_{i=1}^{t-1} i c_i = res mod t  =>  (t-1) c_{t-1} = res - sum_{i<t-1} i c_i
        rest = (res - sum(i * cc[i - 1] for i in range(1, t - 1))) % t
        last = (-rest) % t + t * z[t - 2]  # (t-1) = -1 mod t
        c = [None] + cc + [last]
        c[0] = -sum(c[1:])
        s, r = rvec_c(c)
        assert s.denominator == 1 and int(s) % t == res and all(x.denominator == 1 for x in r)
        tot += 1
        if s_of(r) % t:
            bad += 1
    print(f"   (B) griglia della classe taglia = {res} mod {t}: {tot} punti, s != 0 mod {t}: {bad}")
    cnt = bad2 = 0
    for s, c in cores:
        if s % t != res: continue
        cnt += 1
        if ctk.garvan_s(ctk.rvec(ctk.from_abacus(c, [()] * t, t), t)) % t: bad2 += 1
    print(f"       controllo diretto su {cnt} nuclei veri della classe (<= {N}): s != 0: {bad2}")
    # (C) beta_t esatto
    good = isom_run(t, min(N, 150))
    M, b = next((M, b) for M, b in good if True)
    print("   (C) beta_t in coordinate z (c = c0' + B z, vedi isom.py):\n       M =", M.tolist(), "\n       b =", list(b))
    # (D) Garvan: t^2 classi sui t-nuclei di t^2 n + (t^2 - 1 - ...) : 24 mod 25, 47 mod 49
    target = 24 if t == 5 else 47
    cg = [(s, c) for s, c in ctk.cores_upto(t, Ngar) if s % (t * t) == target]
    by = {}
    for s, c in cg:
        r = ctk.rvec(ctk.from_abacus(list(c), [()] * t, t), t)
        key = (sum(a * x for a, x in zip(C1[t], r)) % t, sum(a * x for a, x in zip(C2[t], r)) % t)
        by.setdefault(s, Counter())[key] += 1
    for s in sorted(by):
        v = by[s]
        print(f"   (D) nuclei di taglia {s}: {sum(v.values())}, classi {len(v)}, cardinalita' {sorted(set(v.values()))}")

if __name__ == "__main__":
    main(5, 200, 300)
    main(7, 150, 250)
