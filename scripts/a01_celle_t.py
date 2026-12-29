# Giro approfondimento (09/12/2026), punto 1: celle a blocchi di z-1 celle per t = 7 (z = 8), t = 11 (z = 10),
# e t = 5 (z = 5) come controllo. Per ogni parola ordinata (da una partizione) calcola i blocchi liberi, la cella
# G = {min F, max F}, la chiave; raggruppa per cella e conta i residui di rank e crank mod t. Una cella di t*m parole
# e' valida se ogni residuo compare al piu' m volte. Uso: a01_celle_t.py t n1,n2,...
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ramo-C'))
from c1_gks import GKS
GK = {}
RT = {5: 4, 7: 5, 11: 6}
from collections import defaultdict, Counter
from multiprocessing import Pool

Z = {5: 5, 7: 8, 11: 10}


def comps(s):
    if s == 0:
        return ['']
    out = [ '1' + w for w in comps(s - 1)]
    if s >= 2:
        out += ['2' + w for w in comps(s - 2)]
    return out


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def word(lam):
    a = lam.count(1)
    big = sorted(x for x in lam if x >= 2)
    return '1' * a + ''.join('2' + '1' * (x - 2) for x in big)


def rank(lam):
    return lam[0] - len(lam)


def crank(lam):
    w = lam.count(1)
    if w == 0:
        return lam[0]
    return sum(1 for x in lam if x > w) - w


def conj(lam):
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0]))


def gk(t, lam):
    if sum(lam) % t != RT[t]:
        return 0
    if t not in GK:
        import random
        random.seed(1)
        GK[t] = GKS(t, RT[t])
    return GK[t].kappa(lam)


def analizza(args):
    t, n, lams = args
    z = Z[t]
    fills = comps(z - 1)
    fidx = {f: i for i, f in enumerate(fills)}
    K = (n - (z - 1)) // z
    res = []
    for lam in lams:
        w = word(lam)
        cuts = {0}
        s = 0
        pos = []
        for ch in w:
            pos.append(s)
            s += int(ch)
            cuts.add(s)
        F = [j for j in range(K + 1) if z * j in cuts and z * j + z - 1 in cuts]
        G = sorted({F[0], F[-1]})
        # sostituisci i blocchi di G con segnaposto
        cellw, key = '', []
        s = 0
        i = 0
        while i < len(w):
            if s in [z * j for j in G]:
                # leggi riempimento
                st = i
                ss = s
                while ss < s + z - 1:
                    ss += int(w[i])
                    i += 1
                f = w[st:i]
                key.append(fidx[f])
                cellw += '#'
                s = ss
            else:
                cellw += w[i]
                s += int(w[i])
                i += 1
        res.append((cellw, tuple(key), rank(lam) % t, crank(lam) % t, crank(conj(lam)) % t, gk(t, lam)))
    return res


if __name__ == '__main__':
    t = int(sys.argv[1])
    ns = [int(x) for x in sys.argv[2].split(',')]
    npr = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    z = Z[t]
    nf = len(comps(z - 1))
    mm = nf // t
    for n in ns:
        assert n % z == z - 1
        L = list(parts(n))
        ch = [(t, n, L[i::npr * 4]) for i in range(npr * 4)]
        with Pool(npr) as P:
            R = [x for r in P.map(analizza, ch) for x in r]
        cells = defaultdict(list)
        for cw, key, *st in R:
            cells[cw].append((key, *st))
        for stat in (0, 1, 2, 3):
            nome = ['rank', 'crank', 'crank_coniugata', 'gks'][stat]
            bad = []
            for cw, L2 in cells.items():
                m = nf ** cw.count("#") // t
                c = Counter(x[1 + stat] for x in L2)
                if max(c.values()) > m:
                    bad.append((cw, m, sorted(c.items())))
            nb1 = sum(1 for b in bad if b[0].count('#') == 1)
            print(f't={t} n={n} p={len(L)} celle_con_ordinate={len(cells)} stat={nome} non_valide={len(bad)} '
                  f'(a un blocco {nb1})', flush=True)
            for b in sorted(bad, key=lambda b: len(b[0]))[:int(os.environ.get("NSHOW", "12"))]:
                print('    ', b)
