"""k47: prova per periodicità del caso 5 | w del Lemma Sigma.
Per ogni alpha in Z^4 (alpha_4 = 1 - sum) ogni alpha è un 5-nucleo (GKS). Le funzioni in gioco sono periodiche:
c1, d, kappa e U mod 5 dipendono da alpha mod 5; kappa(mu_1) mod 5 dipende da alpha mod 125 (A ha det 25, mu_1 =
A^{-1}(cc + B) ha denominatori 5, kappa(mu) usa (S - 1)/5). Quindi la relazione (c1, d) = F(kappa, kappa(mu_1)) vale
su tutti i nuclei di taglia = 24 mod 25 sse vale su alpha in [0,125)^4 con U(alpha) = 4 mod 5.
Formule: r, c1, d, U da k47/polinomi.py; beta, theta, kappa da a09_indipendente/common.py (riscritte vettoriali)."""
import numpy as np

V = np.array([(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0), (0, 0, 0, 1, -1), (1, 1, 0, -1, -1)])
A = np.array([[1, 2, 0, 2], [-1, -1, 1, 1], [2, 1, 2, 0], [0, -2, -2, -1]])
B = np.array([-1, -1, 0, 1])
Ainv5 = np.array([[1, 0, 2, 2], [0, -2, -1, -2], [-1, 1, 1, -1], [2, 2, 0, 1]])   # 5 * A^{-1}
assert (A @ Ainv5 == 5 * np.eye(4, dtype=int)).all()
F = {(0, 0): (3, 2), (0, 1): (3, 0), (0, 2): (3, 3), (0, 3): (3, 1), (0, 4): (3, 4), (1, 0): (1, 0), (1, 1): (1, 3),
     (1, 2): (1, 1), (1, 3): (1, 4), (1, 4): (1, 2), (2, 0): (4, 1), (2, 1): (4, 4), (2, 2): (4, 2), (2, 3): (4, 0),
     (2, 4): (4, 3), (3, 0): (2, 4), (3, 1): (2, 2), (3, 2): (2, 0), (3, 3): (2, 3), (3, 4): (2, 1), (4, 0): (0, 3),
     (4, 1): (0, 1), (4, 2): (0, 4), (4, 3): (0, 2), (4, 4): (0, 0)}
Ftab = np.zeros((5, 5, 2), dtype=np.int64)
for (k, k1), v in F.items(): Ftab[k, k1] = v

def kappa_of_alpha(al):
    return (al[:, 1] + 2 * al[:, 2] + 3 * al[:, 3] + 4 * al[:, 4]) % 5

def kappa_of_charges(mu):
    g = np.cumsum(mu[:, :4], axis=1)
    S = g.sum(1)
    assert ((S - 1) % 5 == 0).all()
    a = (S - 1) // 5
    al = np.stack([g[:, 0] - a, g[:, 1] - 2 * a, g[:, 2] - 2 * a, g[:, 3] - a, a], 1)
    return kappa_of_alpha(al)

M = 125
r = np.arange(M)
tot = bad = 0
for a0 in range(M):
    a1, a2, a3 = [x.ravel() for x in np.meshgrid(r, r, r, indexing="ij")]
    a0v = np.full_like(a1, a0)
    U = (3*a0v**2 + 2*a0v*a1 + 3*a0v*a2 + 4*a0v*a3 - 3*a0v + 2*a1**2 + a1*a2 + 3*a1*a3 - 2*a1 + 2*a2**2 + 2*a2*a3
         - 2*a2 + 3*a3**2 - 3*a3)
    sel = (U % 5 == 4)
    al = np.stack([a0v, a1, a2, a3, 1 - a0v - a1 - a2 - a3], 1)[sel]
    k = kappa_of_alpha(al)
    c1 = (-2 * al[:, 0] + al[:, 1] - al[:, 2] + 2 * al[:, 3]) % 5
    d = (al[:, 2] - al[:, 1]) % 5
    j = (4 - k) % 5                                    # rotazioni beta fino a kappa = 4
    alr = al.copy()
    for t in range(1, 5):
        m = j >= t
        alr[m] = np.roll(alr[m], 1, axis=1)            # beta: (a0..a4) -> (a4, a0, a1, a2, a3)
    assert (kappa_of_alpha(alr) == 4).all()
    cc = alr @ V
    num = (cc[:, :4] + B) @ Ainv5.T
    assert (num % 5 == 0).all()                        # theta^{-1} intero (Lemma 1)
    m4 = num // 5
    mu = np.concatenate([-m4.sum(1, keepdims=True), m4], 1)
    k1 = kappa_of_charges(mu)
    pred = Ftab[k, k1]
    bad += int(((pred[:, 0] != c1) | (pred[:, 1] != d)).sum()); tot += len(al)
print(f"punti alpha mod 125 con taglia = 24 mod 25: {tot}; violazioni di (c1, d) = F(kappa, kappa(mu1)): {bad}")
