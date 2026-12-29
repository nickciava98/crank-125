"""k47: isometrie affini alpha -> eps*P*alpha + t (P permutazione di 5 coordinate, eps = +-1, t intero con
sum t = 1 - eps) che conservano la taglia T(alpha) dei 5-nuclei (polinomio di k47/polinomi.py). Per ognuna:
spostamento di c1, s, d, h (h da tabella su alpha mod 5) e dell'insieme «caso 0» (s + w = 0, w = 4 - U)."""
import itertools
import random
import sys
from collections import defaultdict
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente")
import ctk, common

def T(al):
    a0, a1, a2, a3 = al[:4]
    return (15*a0**2 + 10*a0*a1 + 15*a0*a2 + 20*a0*a3 - 15*a0 + 10*a1**2 + 5*a1*a2 + 15*a1*a3 - 10*a1
            + 10*a2**2 + 10*a2*a3 - 10*a2 + 15*a3**2 - 15*a3 + 4)
def rv(al):
    a0, a1, a2, a3 = al[:4]
    P = 3*a0**2 + 2*a0*a1 + 3*a0*a2 + 4*a0*a3 + 2*a1**2 + a1*a2 + 3*a1*a3 + 2*a2**2 + 2*a2*a3 + 3*a3**2
    return [P - 4*a0 - 3*a1 - 3*a2 - 4*a3 + 2, P - 4*a0 - 2*a1 - 2*a2 - 3*a3 + 1, P - 2*a0 - 2*a1 - a2 - 2*a3,
            P - 2*a0 - a1 - 2*a2 - 2*a3, P - 3*a0 - 2*a1 - 2*a2 - 4*a3 + 1]
H = {}
for size, c in ctk.cores_upto(5, 400):
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    cc, _ = common.core_quotient(list(kap))
    S = sum(sum(cc[:k + 1]) for k in range(4))
    if (S - 1) % 5: continue
    al = common.alpha(cc)
    H[tuple(x % 5 for x in al[:4])] = ctk.garvan_c3(list(kap), 5)
assert len(H) == 625
def st(al):
    r = rv(al)
    s = (r[0] - sum(r[i]**2 - r[i]*r[(i+1) % 5] for i in range(5))) % 5
    w = (4 - (T(al) - 4) // 5) % 5
    return ((2*r[1] - r[2] + r[3] - 2*r[4]) % 5, s, (r[2] - r[3]) % 5, H[tuple(x % 5 for x in al[:4])], (s + w) % 5 == 0)
random.seed(1)
pts = []
while len(pts) < 400:
    a = [random.randint(-6, 6) for _ in range(4)]; pts.append(a + [1 - sum(a)])
found = 0
for eps in (1, -1):
    for P in itertools.permutations(range(5)):
        for t in itertools.product(range(-2, 3), repeat=4):
            t = list(t) + [1 - eps - sum(t)]
            if abs(t[4]) > 4: continue
            f = lambda al: [eps * al[P[i]] + t[i] for i in range(5)]
            if any(T(f(al)) != T(al) for al in pts[:30]): continue
            if any(T(f(al)) != T(al) for al in pts): continue
            found += 1
            sh = defaultdict(set)
            for al in pts:
                A, B = st(al), st(f(al))
                sh["c1"].add((B[0] - A[0]) % 5); sh["s"].add((B[1] - A[1]) % 5); sh["case"].add(A[4] == B[4])
                if A[4]: sh["d0"].add(((B[2] - A[2]) % 5, A[0], (B[0] - A[0]) % 5))
            print(f"eps={eps:+d} P={P} t={t}: c1 {sorted(sh['c1'])} s {sorted(sh['s'])} caso conservato {sh['case']} "
                  f"d0 (dd, c1, dc1) {sorted(sh['d0'])[:6]}{'...' if len(sh['d0']) > 6 else ''}")
print("isometrie trovate:", found)
