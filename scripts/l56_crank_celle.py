# Giro 7 (09/12/2026), punto 4: crank per celle sull'insieme escluso E_n, n = 5k+4.
# Cella di w: G = {min F(w), max F(w)} (primo e ultimo blocco libero), cella = 5^|G| riempimenti di G. Eccezioni (k >= 2):
# (k = 1: 1111.2111 con 2121111) le celle a un solo blocco con base 1111.2111^k / 1111.221.2111^(k-1), 1112.1111.2111^(k-1) / 1112.1111.221.2111^(k-2),
# 122.1111.2111^(k-1) / 122.1111.221.2111^(k-2) si fondono a due a due (10 parole, m = 2).
# Valori: r = rank di Dyson mod 5 sulle ordinate della cella; le parole escluse della cella, in ordine di etichette,
# ricevono in ordine crescente il multinsieme complementare (m copie di ogni residuo meno i valori delle ordinate).
# Allora sum_E zeta^s = -sum_P zeta^rank = 0 (Atkin-Swinnerton-Dyer), purche' ogni valore compaia <= m volte.
# Uso: l56_crank_celle.py check n...   (forza bruta: classi di s su E_n)
import sys
from collections import Counter
from itertools import product
sys.path.insert(0, '.')
from l50_blocchi import free_blocks, refill, ordered, lam_of, comps


def rank(lam):
    return (lam[0] - len(lam)) if lam else 0


def exc_pairs(k):
    out = {}
    if k == 1:
        out['11112111'] = out['2121111'] = ('11112111', '2121111')
        return out
    if k < 2:
        return out
    t = '2111'
    for P in ('', '1112', '122'):
        L = 0 if P == '' else 1
        a = P + '1111' + t * (k - L)
        b = P + '1111' + '221' + t * (k - L - 1)
        out[a] = (a, b)
        out[b] = (a, b)
    return out


def cell(w, n, EXC):
    F = free_blocks(w, n)
    G = tuple(sorted({F[0], F[-1]}))
    base = refill(w, n, {j: 0 for j in G})
    if len(G) == 1 and base in EXC:
        bases = EXC[base]
        mem = [((i, f), refill(x, n, {free_blocks(x, n)[0]: f})) for i, x in enumerate(bases) for f in range(5)]
        return ('X', bases[0]), mem
    mem = [(f, refill(w, n, dict(zip(G, f)))) for f in product(range(5), repeat=len(G))]
    return (base, G), mem


def values(mem):
    m = len(mem) // 5
    S = [x for _, x in mem if ordered(x)]
    c = Counter(rank(lam_of(x)) % 5 for x in S)
    if max(c.values(), default=0) > m:
        return None
    comp = sorted(v for v in range(5) for _ in range(m - c[v]))
    Ex = [x for _, x in sorted(mem) if not ordered(x)]
    return dict(zip(Ex, comp))


if __name__ == '__main__':
    for n in map(int, sys.argv[2:]):
        k = (n - 4) // 5
        EXC = exc_pairs(k)
        done = {}
        cnt = [0] * 5
        bad = 0
        for w in comps(n):
            if ordered(w):
                continue
            if w not in done:
                key, mem = cell(w, n, EXC)
                v = values(mem)
                if v is None:
                    bad += 1
                    v = {x: 0 for _, x in mem}
                done.update(v)
            cnt[done[w]] += 1
        print('n', n, '|E|', sum(cnt), 'classi', cnt, 'celle non valide', bad, flush=True)
