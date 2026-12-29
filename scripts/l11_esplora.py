# Esplorazione (punto 5): costo dei codici composizionali dei t-nuclei (vettori Delta delle orbite GKS) e dei
# t-quozienti, contro il bilancio t*N delle immersioni con finestra in posizione 0 e trucco dei tipi.
import itertools
import sys
from functools import lru_cache

t = int(sys.argv[1])
NS = [int(x) for x in sys.argv[2].split(',')]


def val_code(v):
    # +1 -> '1', -1 -> '21', +2 -> '221', -2 -> '2221', ...
    z = 2 * v - 1 if v > 0 else -2 * v
    return '2' * (z - 1) + '1'


def wv(w):
    return sum(1 if ch == '1' else 2 for ch in w)


def delta_code(D):
    """codice di Delta a partire dalla posizione 0 (Delta_0 != 0): valore, poi lacuna in unario chiusa da '2'"""
    nz = [k for k in range(t) if D[k]]
    out = '1' * (len(nz) - 2) + '2'
    for a, k in enumerate(nz):
        out += val_code(D[k])
        if a + 1 < len(nz):
            out += '1' * (nz[a + 1] - k - 1) + '2'
    return out


def zz(v):
    return 2 * v - 1 if v > 0 else -2 * v


def dense_code(D):
    # le prime t-1 voci di Delta, ciascuna '1'^z '2' (z = zigzag); l'ultima e' -somma
    return ''.join('1' * zz(v) + '2' for v in D[:-1])


def dense2_code(D):
    return ''.join('2' * zz(v) + '1' for v in D[:-1])


def dense3_code(D):
    return ''.join('1' if v == 0 else '2' + val_code(v) for v in D[:-1])


def rho_of(R):
    # sum_{j <= t-2} (j+1) R_j = 1 (mod t): R_{t-2} e' determinata mod t dalle prime t-2 voci
    r = (sum((j + 1) * R[j] for j in range(t - 2)) - 1) % t
    return r if r <= t // 2 else r - t


def cong_code(D):
    rho = rho_of(D)
    w, rem = divmod(D[t - 2] - rho, t)
    assert rem == 0
    return ''.join('2' * zz(v) + '1' for v in D[:t - 2]) + '2' * zz(w) + '1'


CODE = {'gap': delta_code, 'dense': dense_code, 'dense2': dense2_code, 'dense3': dense3_code,
        'cong': cong_code}[sys.argv[3] if len(sys.argv) > 3 else 'cong']
print('argomenti:', ' '.join(sys.argv[1:]), '| codice del nucleo:', CODE.__name__)
if CODE is cong_code:
    # il codice certificato e' quello di l12_moduli711 (Teorema P): controllo di coincidenza
    from l12_moduli711 import Code as _Code12
    _C12 = _Code12(t)


def best_code(D):
    best = None
    for s in range(t):
        R = D[s:] + D[:s]
        if R[0] == 0 and CODE is delta_code:
            continue
        w = CODE(R)
        if CODE is cong_code:
            assert w == _C12.core_code(list(R))
        if best is None or (wv(w), w) < (wv(best), best):
            best = w
    return best


def alpha_from(D):
    # alpha_k - alpha_{k+1} = D_k, sum alpha = 1
    p = [0]
    for k in range(t - 1):
        p.append(p[-1] - D[k])
    s = 1 - sum(p)
    if s % t:
        return None
    return [x + s // t for x in p]


def deltas(i):
    target = 2 * (i + 1)
    B = int(target ** 0.5) + 1
    out = set()

    def rec(pre, rem):
        if len(pre) == t - 1:
            last = -sum(pre)
            if last * last == rem:
                out.add(tuple(pre + [last]))
            return
        for v in range(-B, B + 1):
            if v * v <= rem:
                rec(pre + [v], rem - v * v)
    rec([], target)
    return [D for D in out if alpha_from(list(D)) is not None]


def necklaces(Ds):
    seen = set()
    res = []
    for D in Ds:
        if D in seen:
            continue
        rots = {D[s:] + D[:s] for s in range(t)}
        seen |= rots
        res.append(min(rots))
    return res


def parts(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def iota(p):
    return '1' * p.count(1) + ''.join('2' + '1' * (x - 2) for x in sorted(x for x in p if x >= 2))


def qcode(Q):
    # taglie: per ogni componente fino all'ultima non vuota, '2' per cella e '1' come barra; poi iota delle
    # componenti di taglia >= 2 (una componente di taglia 1 e' (1))
    # m e' noto: ci si ferma quando le taglie lette fanno m; l'ultima componente prende il resto senza stelle
    last = max(a for a in range(t) if Q[a])
    if last < t - 1:
        w = ''.join('2' * sum(Q[a]) + '1' for a in range(last)) + '2' * sum(Q[last])
    else:
        w = ''.join('2' * sum(Q[a]) + '1' for a in range(t - 1))
    return w + ''.join(iota(P) for P in Q if sum(P) >= 2)


@lru_cache(None)
def qcost_max(m):
    if m == 0:
        return 0
    if m > 4:
        return 3 * m + t - 1
    best = 0
    for cut in itertools.combinations_with_replacement(range(m + 1), t - 1):
        sz = [b - a for a, b in zip((0,) + cut, cut + (m,))]
        for Q in itertools.product(*[list(parts(s)) for s in sz]):
            best = max(best, wv(qcode(list(Q))))
    return best


for N in NS:
    worst = []
    for i in range(N + 1):
        Ds = deltas(i)
        nk = necklaces(Ds)
        cm = max(wv(best_code(list(D))) for D in nk) if nk else None
        tot = cm + qcost_max(N - i)
        worst.append((i, len(nk), cm, tot))
        print('t', t, 'N', N, 'i', i, 'orbite nuclei', len(nk), 'costo max nucleo', cm, 'totale max', tot,
              'bilancio', t * N, 'OK' if tot <= t * N else 'NO')
        sys.stdout.flush()
