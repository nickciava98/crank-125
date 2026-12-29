# Giro 7 (09/12/2026): le code Q realizzabili, con un automa finito (prova) e un'enumerazione diretta (controllo).
# Q = parte dopo l'ultimo blocco libero R di una cella: parola di lunghezza 5m (m >= 0) dalla cella assoluta 5R+5,
# senza blocchi liberi (blocco i >= 1 = celle relative 5i-3..5i, libero sse tagli alle posizioni relative 5i-4 e 5i),
# con code non decrescenti (serve perche' la cella abbia ordinate). Contesto di Q non vuota: (yQ, y1Q) = (numero di
# 1 iniziali, coda del primo 2).
# Automa: stato = (p mod 5, taglio alla posizione ≡ 1 mod 5 piu' recente, corsa corrente, ultima coda, yQ, y1Q, visto2).
# Ogni stato raggiungibile ha corsa <= 8 (una corsa di 8 uni contiene un blocco libero, quindi l'automa la rifiuta
# prima); l'insieme degli stati e' finito e la BFS e' esaustiva su tutte le lunghezze.
import sys
from collections import deque


def step(s, t):
    p, c1, run, last, y, y1, seen = s
    L = int(t)
    pos = [p + 1] if t == '1' else [p + 1, p + 2]
    # posizioni attraversate: per un domino la prima non e' un taglio
    for i, q in enumerate(pos):
        r = q % 5
        is_cut = (i == len(pos) - 1)
        if r == 1:
            c1 = is_cut
        if r == 0 and is_cut and c1:
            return None  # blocco libero
    np_ = (p + L) % 5
    if t == '1':
        run += 1
        if not seen:
            y += 1
        if run > 9:
            return None
        return (np_, c1, run, last, y, y1, seen)
    # un 2 chiude la corsa: se gia' visto un 2, la corsa e' la coda del 2 precedente
    if seen:
        if last is not None and run < last:
            return None
        if y1 is None:
            y1 = run
        last = run
    return (np_, c1, 0, last, y, y1, True)


def accept(s):
    p, c1, run, last, y, y1, seen = s
    if p != 0 or not seen:
        return None
    if last is not None and run < last:
        return None
    return (y, run if y1 is None else y1)


def automa():
    s0 = (0, True, 0, None, 0, None, False)  # posizione 0 = taglio (≡ 0); la posizione 1 non ancora vista
    seen = {s0}
    dq = deque([s0])
    ctx = set()
    while dq:
        s = dq.popleft()
        a = accept(s)
        if a is not None and s != s0:
            ctx.add(a)
        for t in '12':
            u = step(s, t)
            if u is not None and u not in seen:
                seen.add(u)
                dq.append(u)
    return ctx, len(seen)


def ok(w):
    a = w.find('2')
    if a < 0:
        return False
    b = [len(x) for x in w[a + 1:].split('2')]
    if any(b[i] > b[i + 1] for i in range(len(b) - 1)):
        return False
    cuts = {0}
    p = 0
    for ch in w:
        p += int(ch)
        cuts.add(p)
    return p % 5 == 0 and not any(5 * i - 4 in cuts and 5 * i in cuts for i in range(1, p // 5 + 1))


def comps(n):
    if n == 0:
        yield ''
        return
    for c in comps(n - 1):
        yield '1' + c
    if n >= 2:
        for c in comps(n - 2):
            yield '2' + c


if __name__ == '__main__':
    ctx, ns = automa()
    print('automa: stati raggiungibili', ns, 'contesti realizzabili', sorted(ctx))
    for L in (5, 10, 15, 20, 25):
        c = set()
        ex = {}
        for w in comps(L):
            if ok(w):
                a = w.find('2')
                b = [len(x) for x in w[a + 1:].split('2')]
                c.add((a, b[0]))
                ex.setdefault((a, b[0]), []).append(w)
        print('enumerazione diretta, lunghezza', L, 'contesti', sorted(c), 'parole', {k: v for k, v in ex.items()})
