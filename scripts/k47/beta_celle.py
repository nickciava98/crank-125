"""k47: Lemma Sigma punto per punto. Per ogni 5-nucleo kappa di taglia N = 4 mod 5, N <= Nmax, e w = (24-N)/5 mod 5:
beta di GKS (a09_indipendente/common.py) conserva la taglia, sposta c1 di una costante delta, conserva s mod 5,
e conserva d = r2 - r3 (se s + w = 0) e h = c3(kappa) (se s + w != 0)?  Allora Phi(kappa, Q) = (beta kappa, Q)
manda la cella (c1, c2) in (c1 + delta, c2) e conserva il 5-quoziente."""
import sys
from collections import Counter
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente")
import ctk
import common

Nmax = int(sys.argv[1]) if __name__ == "__main__" else 0
def stats(c):
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    r = ctk.rvec(kap, 5)
    return (sum(kap), (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5, ctk.garvan_s(r) % 5, (r[2] - r[3]) % 5,
            ctk.garvan_c3(list(kap), 5))

delta = Counter(); bad = Counter(); tot = 0
for size, c in ctk.cores_upto(5, Nmax):
    if size % 5 != 4:
        continue
    # convenzione delle cariche: common.core_quotient usa M = max(5, 5*ceil(l/5)), ctk.abacus B = 5*ceil(l/5)
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    cc, _ = common.core_quotient(list(kap))
    bc = common.beta_map(cc)
    kb = ctk.from_abacus(list(bc), [()] * 5, 5)
    cb, _ = ctk.abacus(kb, 5)
    S0 = stats(c); S1 = stats(cb)
    w = ((24 - size) // 5) % 5
    tot += 1
    if S1[0] != S0[0]: bad["taglia"] += 1
    delta[(S1[1] - S0[1]) % 5] += 1
    if S1[2] != S0[2]: bad["s"] += 1
    if (S0[2] + w) % 5 == 0 and S1[3] != S0[3]: bad["d cambia nel caso 5|w (atteso: li Psi usa E25, non beta)"] += 1
    if (S0[2] + w) % 5 != 0 and S1[4] != S0[4]: bad["h (caso s+w!=0)"] += 1
print(f"nuclei di taglia = 4 mod 5, <= {Nmax}: {tot}; spostamento di c1 sotto beta: {dict(delta)}; violazioni: {dict(bad) or 'nessuna'}")
