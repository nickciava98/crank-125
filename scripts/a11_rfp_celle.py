# Punto 2 (RF'): celle del Teorema CC con il crank GKS letto sulla parola (K, regolare) al posto del rank, e con il
# linguaggio regolare Lam_B (nessuna discesa t_i > t_{i+1} con t_{i+1} < B) al posto delle ordinate.
# Per ogni cella C (blocchi G = {L, R} o solo il primo blocco libero, modo 'L') conta i residui di K su C ∩ Lam_B e
# controlla che ognuno compaia al più |C|/5 volte. Uso: a11_rfp_celle.py modo B n...
import sys
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from l26_feat import comps
from l33_krev import K, split

FILLS = ['1111', '112', '121', '211', '22']


def cuts(w):
    s, c = 0, {0}
    for x in w:
        s += int(x); c.add(s)
    return c


def free(w, k):
    c = cuts(w)
    return [j for j in range(k + 1) if 5 * j in c and 5 * j + 4 in c]


def refill(w, j, f):
    s, i = 0, 0
    while s < 5 * j:
        s += int(w[i]); i += 1
    a = i
    while s < 5 * j + 4:
        s += int(w[i]); i += 1
    return w[:a] + f + w[i:]


def inlam(w, B):
    a, b = split(w)
    return all(not (b[i] > b[i + 1] and b[i + 1] < B) for i in range(len(b) - 1))


def run(modo, B, n):
    k = (n - 4) // 5
    seen = set()
    bad = Counter(); tot = Counter(); esempi = {}
    for w in comps(n):
        F = free(w, k)
        G = [F[0]] if modo == 'L' else sorted({F[0], F[-1]})
        base = w
        for j in G:
            base = refill(base, j, '1111')
        if base in seen:
            continue
        seen.add(base)
        mem = [base]
        for j in G:
            mem = [refill(v, j, f) for v in mem for f in FILLS]
        m = len(mem) // 5
        vals = Counter(K(v) for v in mem if inlam(v, B))
        tot[len(mem)] += 1
        if vals and max(vals.values()) > m:
            bad[len(mem)] += 1
            esempi.setdefault(len(mem), (base, dict(vals)))
    return tot, bad, esempi


if __name__ == '__main__':
    modo, B = sys.argv[1], int(sys.argv[2])
    for n in map(int, sys.argv[3:]):
        tot, bad, es = run(modo, B, n)
        print('modo', modo, 'B', B, 'n', n, 'celle', dict(tot), 'non valide', dict(bad), 'esempi', es, flush=True)
