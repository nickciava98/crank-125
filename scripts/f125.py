# Lato composizioni: finestre libere di livello P (P = 5, 25, ...), Teorema F25 e la sua estensione F125.
# Una parola w in 1 e 2 copre le celle 1..n; i bordi sono le somme parziali (0 compreso).
# Finestra di livello P in posizione i: celle P*i+1 .. P*i+P-1; e' libera se ci sono bordi dopo P*i e dopo P*i+P-1.
import random

W4 = ['1111', '112', '121', '211', '22']


def borders(w):
    S = {0}
    p = 0
    for ch in w:
        p += 1 if ch == '1' else 2
        S.add(p)
    return S, p


def free_windows(w, P):
    S, n = borders(w)
    assert (n + 1) % P == 0
    K = (n + 1) // P - 1
    return [i for i in range(K + 1) if P * i in S and P * i + P - 1 in S]


def cut(w, a, b):
    """divide w ai bordi a <= b: (celle 1..a, celle a+1..b, celle b+1..n)"""
    x = y = z = ''
    p = 0
    for ch in w:
        p += 1 if ch == '1' else 2
        if p <= a:
            x += ch
        elif p <= b:
            y += ch
        else:
            z += ch
    return x, y, z


def blocks(word, P):
    out = []
    cur = ''
    p = 0
    for ch in word:
        cur += ch
        p += 1 if ch == '1' else 2
        if p % P == 0:
            out.append(cur)
            cur = ''
    assert cur == ''
    return out


def single_window_parts(w, P):
    """Lemma U (livello P): w = (F 2)^i  finestra  (2 F)^(K-i), F tassellatura di P-2 celle."""
    i = free_windows(w, P)[0]
    pre, win, post = cut(w, P * i, P * i + P - 1)
    fl = []
    for b in blocks(pre, P):
        assert b[-1] == '2'
        fl.append(b[:-1])
    for b in blocks(post, P):
        assert b[0] == '2'
        fl.append(b[1:])
    return i, win, fl


def single_window_build(i, win, fl):
    return ''.join(f + '2' for f in fl[:i]) + win + ''.join('2' + f for f in fl[i:])


def shift5(i):
    return 5 * (i // 5) + (i % 5 + 1) % 5


# ---------------- F25 su W_{25k+24} (finestre di livello 5) ----------------
def f25_t1(w):
    i = free_windows(w, 5)[0]
    a, b, c = cut(w, 5 * i, 5 * i + 4)
    return a + W4[(W4.index(b) + 1) % 5] + c


def f25_t2(w):
    fw = free_windows(w, 5)
    if len(fw) >= 2:
        i = fw[1]
        a, b, c = cut(w, 5 * i, 5 * i + 4)
        return a + W4[(W4.index(b) + 1) % 5] + c
    i, win, fl = single_window_parts(w, 5)
    return single_window_build(shift5(i), win, fl)


def f25_labels(w):
    fw = free_windows(w, 5)
    l1 = W4.index(cut(w, 5 * fw[0], 5 * fw[0] + 4)[1])
    if len(fw) >= 2:
        return l1, W4.index(cut(w, 5 * fw[1], 5 * fw[1] + 4)[1])
    return l1, fw[0] % 5


# ---------------- F125 su W_{125k+124}: finestre di livello 25 ----------------
def _refill25(w, i, f):
    a, b, c = cut(w, 25 * i, 25 * i + 24)
    return a + f(b) + c


def f125_t1(w):
    return _refill25(w, free_windows(w, 25)[0], f25_t1)


def f125_t2(w):
    return _refill25(w, free_windows(w, 25)[0], f25_t2)


def f125_t3(w):
    fw = free_windows(w, 25)
    if len(fw) >= 2:
        return _refill25(w, fw[1], f25_t1)
    i, win, fl = single_window_parts(w, 25)
    return single_window_build(shift5(i), win, fl)


def f125_labels(w):
    fw = free_windows(w, 25)
    l1, l2 = f25_labels(cut(w, 25 * fw[0], 25 * fw[0] + 24)[1])
    if len(fw) >= 2:
        l3 = f25_labels(cut(w, 25 * fw[1], 25 * fw[1] + 24)[1])[0]
    else:
        l3 = fw[0] % 5
    return l1, l2, l3


# ---------------- caso generale: (Z/5)^e su W_{5^e (k+1) - 1} ----------------
def gens(e):
    """generatori del Teorema F_{5^e}; per e = 2 sono quelli di F25, per e = 3 quelli di F125"""
    if e == 1:
        def rot(w):
            i = free_windows(w, 5)[0]
            a, b, c = cut(w, 5 * i, 5 * i + 4)
            return a + W4[(W4.index(b) + 1) % 5] + c
        return [rot]
    P = 5 ** (e - 1)
    inner = gens(e - 1)

    def refill(w, i, f):
        a, b, c = cut(w, P * i, P * i + P - 1)
        return a + f(b) + c

    def on_first(j):
        return lambda w: refill(w, free_windows(w, P)[0], inner[j])

    def last(w):
        fw = free_windows(w, P)
        if len(fw) >= 2:
            return refill(w, fw[1], inner[0])
        i, win, fl = single_window_parts(w, P)
        return single_window_build(shift5(i), win, fl)
    return [on_first(j) for j in range(e - 1)] + [last]


# ---------------- variante G3: tre finestre di livello 5 su W_{125k+124} ----------------
def two_window_parts(w):
    """parola con esattamente due finestre libere di livello 5 -> (tipo, terna, f, x, W1, W2).
    Forma: (f2)^i W1 (2f)^a T (f2)^b W2 (2f)^c, T = '1' (tipo 1) oppure '2'+x+'2', x in {'11','2'} (tipo 6)."""
    S, n = borders(w)
    K = (n + 1) // 5 - 1
    i, j = free_windows(w, 5)
    pre, W1, rest = cut(w, 5 * i, 5 * i + 4)
    mid, W2, post = cut(rest, 5 * j - 5 * i - 4, 5 * j - 5 * i)
    fl = [b[:-1] for b in blocks(pre, 5)]
    a = 0
    k = 0
    while True:
        if mid[k] == '1':
            typ, x = 1, None
            k += 1
            break
        blk, p = '', 0
        while p < 5 and k < len(mid):
            blk += mid[k]
            p += 1 if mid[k] == '1' else 2
            k += 1
        if p == 5:
            fl.append(blk[1:])
            a += 1
            continue
        typ, x = 6, blk[1:-1]
        break
    for b in blocks(mid[k:], 5):
        fl.append(b[:-1])
    for b in blocks(post, 5):
        fl.append(b[1:])
    if typ == 1:
        trip = (i, i + 1 + a, j + 1)
    else:
        trip = (i, i + 1 + a, j)
    return typ, trip, fl, x, W1, W2, K


def two_window_build(typ, trip, fl, x, W1, W2, K):
    i, p, j = trip
    if typ == 1:
        j -= 1
        a, b = p - i - 1, j - p
        T = '1'
    else:
        a, b = p - i - 1, j - p - 1
        T = '2' + x + '2'
    c = K - j
    it = iter(fl)
    out = ''.join(next(it) + '2' for _ in range(i)) + W1
    out += ''.join('2' + next(it) for _ in range(a)) + T + ''.join(next(it) + '2' for _ in range(b))
    out += W2 + ''.join('2' + next(it) for _ in range(c))
    assert next(it, None) is None
    return out


def _pi(xv, K):
    return xv if xv == K + 1 else 5 * (xv // 5) + (xv % 5 + 1) % 5


def _rot_fill(w, idx):
    i = free_windows(w, 5)[idx]
    a, b, c = cut(w, 5 * i, 5 * i + 4)
    return a + W4[(W4.index(b) + 1) % 5] + c


def g3_t1(w):
    return _rot_fill(w, 0)


def g3_t2(w):
    if len(free_windows(w, 5)) >= 2:
        return _rot_fill(w, 1)
    i, win, fl = single_window_parts(w, 5)
    return single_window_build(shift5(i), win, fl)


def g3_t3(w):
    fw = free_windows(w, 5)
    if len(fw) >= 3:
        return _rot_fill(w, 2)
    if len(fw) == 2:
        typ, trip, fl, x, W1, W2, K = two_window_parts(w)
        trip = tuple(sorted(_pi(t, K) for t in trip))
        return two_window_build(typ, trip, fl, x, W1, W2, K)
    i, win, fl = single_window_parts(w, 5)
    i2 = 25 * (i // 25) + 5 * ((i // 5 + 1) % 5) + i % 5
    return single_window_build(i2, win, fl)


def g3_labels(w):
    fw = free_windows(w, 5)
    fills = [W4.index(cut(w, 5 * i, 5 * i + 4)[1]) for i in fw[:3]]
    if len(fw) >= 3:
        return tuple(fills)
    if len(fw) == 2:
        typ, trip, fl, x, W1, W2, K = two_window_parts(w)
        moved = sum(1 for t in trip if t != K + 1)
        s = sum(t % 5 for t in trip if t != K + 1)
        return fills[0], fills[1], (s * pow(moved, -1, 5)) % 5
    return fills[0], fw[0] % 5, (fw[0] // 5) % 5


# ---------------- campionamento uniforme ----------------
_FIB = [1, 1]


def ntil(m):
    while len(_FIB) <= m + 1:
        _FIB.append(_FIB[-1] + _FIB[-2])
    return _FIB[m] if m >= 0 else 0   # tassellature di m celle = F(m+1)


def rand_word(n, rng):
    out = []
    while n > 0:
        if n == 1 or rng.randrange(ntil(n)) < ntil(n - 1):
            out.append('1')
            n -= 1
        else:
            out.append('2')
            n -= 2
    return ''.join(out)
