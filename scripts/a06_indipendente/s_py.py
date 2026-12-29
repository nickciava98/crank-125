import hashlib
import sys
from collections import defaultdict
from fractions import Fraction

PARAMS = {7: 8, 11: 10}


def all_words(n):
    out = []

    def rec(p, cur):
        if p == n:
            out.append("".join(cur))
            return
        for letter, v in (("1", 1), ("2", 2)):
            if p + v <= n:
                cur.append(letter)
                rec(p + v, cur)
                cur.pop()

    rec(0, [])
    return out


def nwords(s):
    a, b = 1, 1
    for _ in range(s):
        a, b = b, a + b
    return a


def cuts(w):
    c = {0}
    p = 0
    for ch in w:
        p += int(ch)
        c.add(p)
    return c


def parse(w):
    a = 0
    while a < len(w) and w[a] == "1":
        a += 1
    ts = []
    i = a
    while i < len(w):
        i += 1
        k = 0
        while i < len(w) and w[i] == "1":
            k += 1
            i += 1
        ts.append(k)
    return a, ts


def is_ordered(w):
    _, ts = parse(w)
    return all(ts[i] <= ts[i + 1] for i in range(len(ts) - 1))


def crank(parts):
    omega = sum(1 for x in parts if x == 1)
    if omega == 0:
        return max(parts)
    mu = sum(1 for x in parts if x > omega)
    return mu - omega


def psi(w):
    a, ts = parse(w)
    return [1] * a + [x + 2 for x in ts]


def subword(w, a, b):
    p = 0
    res = []
    for ch in w:
        start = p + 1
        p += int(ch)
        if start >= a and p <= b:
            res.append(ch)
    return "".join(res)


def structure(w, t, n):
    z = PARAMS[t]
    K = (n - (z - 1)) // z
    c = cuts(w)
    F = [j for j in range(K + 1) if z * j in c and z * j + z - 1 in c]
    if not F:
        return None
    L, R = min(F), max(F)
    pieces = []
    for j in sorted({L, R}):
        pieces.append((z * j + 1, z * j + z - 1, "B"))
    if L == R:
        if L >= 1:
            pieces.append((z * (L - 1) + 1, z * (L - 1) + z - 2, "S"))
        for d in (1, 2):
            if L + d <= K:
                pieces.append((z * (L + d) + 2, z * (L + d) + z - 1, "S"))
    pieces.sort()
    bad = [pc for pc in pieces if not (pc[0] - 1 in c and pc[1] in c)]
    return L, R, pieces, bad, c


def run(t, n):
    z = PARAMS[t]
    assert (n - (z - 1)) % z == 0
    W = all_words(n)
    assert len(W) == nwords(n)
    anomalies = []
    cells = defaultdict(list)
    for w in W:
        st = structure(w, t, n)
        if st is None:
            anomalies.append("F vuoto: " + w)
            continue
        L, R, pieces, bad, c = st
        if bad:
            anomalies.append("pezzo non coperto: %s %s" % (w, bad))
            continue
        cid = []
        p = 0
        for ch in w:
            start = p + 1
            p += int(ch)
            if any(a <= start and p <= b for a, b, _ in pieces):
                if not cid or cid[-1] != "*":
                    cid.append("*")
            else:
                cid.append(ch)
        key = tuple(subword(w, a, b) for a, b, _ in pieces)
        cells[(L, R, tuple(pieces), "".join(cid))].append((key, w))
    s = {}
    classes = [0] * t
    total = 0
    max_ratio = Fraction(0)
    over = 0
    for (L, R, pieces, _), members in cells.items():
        size = 1
        for a, b, _k in pieces:
            size *= nwords(b - a + 1)
        if len(members) != size:
            anomalies.append("cella di taglia %d invece di %d" % (len(members), size))
        total += len(members)
        m, r = divmod(size, t)
        if r:
            anomalies.append("|C| non divisibile per t")
        members.sort()
        V = [0] * t
        n_ord = 0
        for _key, w in members:
            if is_ordered(w):
                V[crank(psi(w)) % t] += 1
                n_ord += 1
        ratio = Fraction(n_ord, m)
        max_ratio = max(max_ratio, ratio)
        if n_ord > m:
            over += 1
        comp = []
        for res in range(t):
            if V[res] > m:
                anomalies.append("residuo %d compare %d > m volte" % (res, V[res]))
            comp.extend([res] * (m - V[res]))
        i = 0
        for _key, w in members:
            if not is_ordered(w):
                s[w] = comp[i]
                classes[comp[i]] += 1
                i += 1
        if i != len(comp):
            anomalies.append("Comp non esaurito")
    if total != len(W):
        anomalies.append("somma taglie %d != F(n+1) %d" % (total, len(W)))
    h = hashlib.sha256()
    n_E = 0
    for w in sorted(W):
        if not is_ordered(w):
            n_E += 1
            h.update(("%s %d\n" % (w, s[w])).encode())
    n_ordered_total = len(W) - n_E
    return {
        "t": t,
        "n": n,
        "W": len(W),
        "E": n_E,
        "ordinate": n_ordered_total,
        "celle": len(cells),
        "max_ratio": max_ratio,
        "over": over,
        "classes": classes,
        "sha256": h.hexdigest(),
        "anomalies": anomalies,
    }


if __name__ == "__main__":
    t, n = int(sys.argv[1]), int(sys.argv[2])
    r = run(t, n)
    print("t=%d n=%d |W|=%d |E|=%d ordinate=%d" % (r["t"], r["n"], r["W"], r["E"], r["ordinate"]))
    print("celle=%d max_ordinate/m=%s (%.6f) celle_con_piu_di_m=%d" % (
        r["celle"], r["max_ratio"], float(r["max_ratio"]), r["over"]))
    print("classi=%s somma=%d" % (r["classes"], sum(r["classes"])))
    print("sha256=%s" % r["sha256"])
    print("anomalie=%d" % len(r["anomalies"]))
    for a in r["anomalies"][:20]:
        print("  " + a)
