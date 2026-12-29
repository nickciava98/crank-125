# Punto 5 (round 3, 08/12/2026): immersione equivariante senza scelte per t = 7, 11 fuori da C_sep.
# iota_t(l) = F[b*t + kappa(l)] . coda, con
#   V = cod_nucleo(Delta normale) . cod_quoziente(Q) . 1^pad   (valore t*N, n = t*N + r_t),
#   P = il prefisso minimo di V di valore >= d_t = z-1-r_t; b = indice di P fra i F(d_t+2) prefissi possibili;
#   coda = V senza P, piu' un '1' se P vale d_t + 1.
# La finestra in posizione 0 (celle 1..z-1) e' la prima a primo taglio: l'azione di Z/t la ruota nel blocco b.
import os
import random
import sys
from collections import Counter
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'ramo-C'))
random.seed(12345)
from c1_gks import GKS, abacus, unabacus, parts  # noqa: E402
from c2_finestra import Window  # noqa: E402

PAR = {7: (5, 8), 11: (6, 10)}   # t: (r_t, z(t))


def wv(w):
    return sum(1 if ch == '1' else 2 for ch in w)


def zz(v):
    return 2 * v - 1 if v > 0 else -2 * v


def unzz(z):
    return (z + 1) // 2 if z % 2 else -(z // 2)


def iota(p):
    return '1' * p.count(1) + ''.join('2' + '1' * (x - 2) for x in sorted(x for x in p if x >= 2))


def iota_inv(w):
    k = 0
    while k < len(w) and w[k] == '1':
        k += 1
    out = [1] * k
    rest = w[k:]
    while rest:
        assert rest[0] == '2'
        j = 1
        while j < len(rest) and rest[j] == '1':
            j += 1
        out.append(j + 1)
        rest = rest[j:]
    return tuple(sorted(out, reverse=True))


def prefixes(d):
    """i prefissi minimi di valore >= d, in ordine lessicografico"""
    out = []

    def rec(w):
        if wv(w) >= d:
            out.append(w)
            return
        rec(w + '1')
        rec(w + '2')
    rec('')
    return sorted(out)


class Code:
    def __init__(self, t):
        self.t = t
        self.r, self.z = PAR[t]
        self.d = self.z - 1 - self.r
        self.G = GKS(t, self.r)
        self.Wd = Window(t, self.z)
        self.P = prefixes(self.d)
        assert len(self.P) * t == len(self.Wd.F), (len(self.P), len(self.Wd.F))

    # --- nucleo: Delta_k = alpha_k - alpha_{k+1}; codice delle prime t-2 voci e di w ---
    def rho(self, R):
        t = self.t
        r = (sum((j + 1) * R[j] for j in range(t - 2)) - 1) % t
        return r if r <= t // 2 else r - t

    def core_code(self, R):
        t = self.t
        w, rem = divmod(R[t - 2] - self.rho(R), t)
        assert rem == 0
        return ''.join('2' * zz(v) + '1' for v in R[:t - 2]) + '2' * zz(w) + '1'

    def core_decode(self, V, i):
        t = self.t
        R = []
        for _ in range(t - 1):
            z = 0
            while V[i] == '2':
                z += 1
                i += 1
            i += 1
            R.append(unzz(z))
        w = R.pop()
        R.append(self.rho(R) + t * w)
        R.append(-sum(R))
        return R, i

    def normal(self, alpha):
        t = self.t
        D = [alpha[k] - alpha[(k + 1) % t] for k in range(t)]
        best = None
        for s in range(t):
            R = D[s:] + D[:s]
            w = self.core_code(R)
            if best is None or (wv(w), w) < (wv(best[1]), best[1]):
                best = (R, w)
        return best

    # --- quoziente, con m noto ---
    def q_code(self, Q):
        t = self.t
        if not any(Q):
            return ''
        last = max(a for a in range(t) if Q[a])
        if last < t - 1:
            w = ''.join('2' * sum(Q[a]) + '1' for a in range(last)) + '2' * sum(Q[last])
        else:
            w = ''.join('2' * sum(Q[a]) + '1' for a in range(t - 1))
        return w + ''.join(iota(P) for P in Q if sum(P) >= 2)

    def q_decode(self, V, i, m):
        t = self.t
        sz = []
        if m:
            tot = 0
            while True:
                s = 0
                while tot + s < m and V[i] == '2':
                    s += 1
                    i += 1
                sz.append(s)
                tot += s
                if tot == m:
                    break
                assert V[i] == '1'
                i += 1
                if len(sz) == t - 1:
                    sz.append(m - tot)
                    break
        sz += [0] * (t - len(sz))
        Q = []
        for s in sz:
            if s == 0:
                Q.append(())
            elif s == 1:
                Q.append((1,))
            else:
                j, v = i, 0
                while v < s:
                    v += 1 if V[j] == '1' else 2
                    j += 1
                Q.append(iota_inv(V[i:j]))
                i = j
        return Q, i

    # --- immersione ---
    def iota(self, l):
        t = self.t
        n = sum(l)
        N = (n - self.r) // t
        c, Q = abacus(l, t)
        alpha = self.G.alpha(c)
        kap = sum(k * x for k, x in enumerate(alpha)) % t
        R, cw = self.normal(alpha)
        V = cw + self.q_code(Q)
        cost = wv(V)
        assert cost <= t * N, (cost, t * N)
        V += '1' * (t * N - cost)
        j, v = 0, 0
        while v < self.d:
            v += 1 if V[j] == '1' else 2
            j += 1
        P = V[:j]
        b = self.P.index(P)
        tail = V[j:] + ('1' if v == self.d + 1 else '')
        return self.Wd.F[b * t + kap] + tail, cost

    def decode(self, w, n):
        t = self.t
        N = (n - self.r) // t
        pre, seg, post = self.Wd.split(w)
        assert pre == ''
        b, kap = divmod(self.Wd.idx[seg], t)
        V = self.P[b] + post
        R, i = self.core_decode(V, 0)
        i_core = sum(x * x for x in R) // 2 - 1
        Q, i = self.q_decode(V, i, N - i_core)
        assert set(V[i:]) <= {'1'}
        p = [0]
        for k in range(t - 1):
            p.append(p[-1] - R[k])
        s = 1 - sum(p)
        assert s % t == 0
        alpha = [x + s // t for x in p]
        for _ in range(t):
            if sum(k * x for k, x in enumerate(alpha)) % t == kap:
                break
            alpha = [alpha[-1]] + alpha[:-1]
        return unabacus(self.G.nvec(alpha), Q, t)


CODES = {}


def get(t):
    if t not in CODES:
        CODES[t] = Code(t)
    return CODES[t]


def check(arg):
    t, l = arg
    C = get(t)
    n = sum(l)
    w, cost = C.iota(l)
    ok_len = wv(w) == n
    ok_win = C.Wd.split(w)[0] == ''
    ok_dec = C.decode(w, n) == l
    ok_eq = C.iota(C.G.beta(l))[0] == C.Wd.act(w)
    return (ok_len, ok_win, ok_dec, ok_eq), w


_PT = {}


def pcount(n, m):
    if n == 0:
        return 1
    if m == 0:
        return 0
    key = (n, m)
    if key not in _PT:
        _PT[key] = sum(pcount(n - k, k) for k in range(1, min(n, m) + 1))
    return _PT[key]


def rand_partition(n, rng):
    out = []
    m = n
    while n > 0:
        x = rng.randrange(pcount(n, min(n, m)))
        for k in range(min(n, m), 0, -1):
            c = pcount(n - k, k)
            if x < c:
                out.append(k)
                n -= k
                m = k
                break
            x -= c
    return tuple(out)


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    pool = Pool(procs)
    for t, n in ((11, 39), (7, 47)):
        P = list(parts(n))
        res = pool.map(check, [(t, l) for l in P], chunksize=200)
        words = [w for _, w in res]
        print('t', t, 'n', n, 'tutte le partizioni', len(P), 'esiti (lunghezza, finestra in 0, decodifica, equivarianza)',
              dict(Counter(r for r, _ in res)), 'parole distinte', len(set(words)))
        sys.stdout.flush()
    for t, n in ((7, 103), (7, 159), (11, 149), (11, 259)):
        rng = random.Random(1000 + n)
        P = [rand_partition(n, rng) for _ in range(3000)]
        res = pool.map(check, [(t, l) for l in P], chunksize=50)
        print('t', t, 'n', n, 'campioni', len(P), 'distinti', len(set(P)), 'esiti', dict(Counter(r for r, _ in res)),
              'parole distinte', len(set(w for _, w in res)))
        sys.stdout.flush()
