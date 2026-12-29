"""k47: sui 5-nuclei di taglia N <= Nmax, la legge congiunta di (s mod 5, d = r2-r3 mod 5, h = c3(kappa) mod 5)
fra i nuclei con c1 = j non dipende da j? (Riduzione del Lemma Sigma al livello dei nuclei.)"""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/toolkit"))
import ctk

Nmax = int(sys.argv[1])
law = defaultdict(Counter)
cores = ctk.cores_upto(5, Nmax)
for size, c in cores:
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    assert sum(kap) == size
    r = ctk.rvec(kap, 5)
    c1 = (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5
    key = (ctk.garvan_s(r) % 5, (r[2] - r[3]) % 5, ctk.garvan_c3(list(kap), 5))
    law[(size, c1)][key] += 1
bad = [N for N in range(Nmax + 1) if len({tuple(sorted(law[(N, j)].items())) for j in range(5)}) > 1]
print(f"nuclei di taglia <= {Nmax}: {len(cores)}; taglie in cui la legge di (s,d,h) dipende da c1: {bad if bad else 'nessuna'}")
# controllo: la legge del solo c1 è uniforme (GKS)
print("GKS (c1 uniforme a taglia fissata):", all(len({sum(law[(N, j)].values()) for j in range(5)}) == 1 for N in range(Nmax + 1)))

# condizione esatta del Lemma Sigma: per N = |kappa| = 4 mod 5, w con n = N + 5w, mu in Z/5, c2 in Z/5:
# #{kappa : |kappa| = N, c1 = j, c2(kappa, w, mu) = c2} indipendente da j
def c2_of(key, w, mu):
    s, d, h = key
    return d if (s + w) % 5 == 0 else (h + mu) % 5
print("N (=4 mod 5): c1 uniforme? | condizione del Lemma Sigma per n = 24 mod 25, ogni mu, c2?")
for N in range(4, Nmax + 1, 5):
    unif = len({sum(law[(N, j)].values()) for j in range(5)}) == 1
    ok = True
    # n = 24 mod 25 (le progressioni di Garvan): w = (n - N)/5 = (24 - N)/5 mod 5
    for w in [((24 - N) // 5) % 5]:
        for mu in range(5):
            for c2 in range(5):
                cnt = {sum(v for key, v in law[(N, j)].items() if c2_of(key, w, mu) == c2) for j in range(5)}
                ok &= len(cnt) == 1
    print(f"  N={N:3d}: nuclei {sum(sum(law[(N,j)].values()) for j in range(5)):3d}  c1 uniforme {unif}  Sigma {ok}")
