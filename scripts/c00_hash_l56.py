# Giro certezza (09/12/2026), punto 2a: impronta canonica di s (l56) su E_n.
# Formato: per n, le parole di W_n in ordine lessicografico ('1' < '2'); per ogni parola non ordinata la riga "w s\n";
# sha256 della concatenazione. Uso: c00_hash_l56.py n...  (un processo per n)
import sys, hashlib
from multiprocessing import Pool
sys.path.insert(0, '.')
from l56_crank_celle import exc_pairs, cell, values
from l50_blocchi import comps, ordered


def run(n):
    k = (n - 4) // 5
    EXC = exc_pairs(k)
    done = {}
    h = hashlib.sha256()
    cnt = [0] * 5
    for w in comps(n):
        if ordered(w):
            continue
        if w not in done:
            v = values(cell(w, n, EXC)[1])
            assert v is not None
            done.update(v)
        s = done.pop(w)
        cnt[s] += 1
        h.update(f'{w} {s}\n'.encode())
    return n, cnt, h.hexdigest()


if __name__ == '__main__':
    ns = list(map(int, sys.argv[1:]))
    with Pool(len(ns)) as P:
        for n, cnt, hx in P.imap(run, ns):
            print('n', n, 'classi', cnt, 'sha256', hx, flush=True)
