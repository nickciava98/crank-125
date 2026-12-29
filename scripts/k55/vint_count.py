"""k55: V intermedi per conteggio. Per ogni rappresentante V (vint_alljobs.txt) e ogni classe di A0 (filtro come in
kstabc2/3) che contiene nodi di X', K' = J-uple con tutti i residui <= 3 e valori dei funzionali di V uguali alla classe.
Una mossa utile su K' (f o g = f + c) e' libera su ogni K'_t (t = taglia totale dei componenti di J, conservata perche'
gli altri componenti restano fermi), quindi richiede 5 | |K'_t| per ogni t. Se per qualche t <= Tmax |K'_t| non e'
multiplo di 5, la classe non ha mosse utili di nessun tipo (affini o no) dentro X'.
Conteggi esatti mod 5 per convoluzione delle serie dei nuclei per residuo.
Uso: python k55/vint_count.py Tmax"""
import sys, itertools
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, "../toolkit")
import ctk
T = int(sys.argv[1]) if len(sys.argv) > 1 else 80
N = T + 2
sig = np.zeros(N + 1, dtype=np.int64)
for d in range(1, N + 1):
    if d % 5: sig[d::d] += [0, 1, -1, -1, 1][d % 5] * (np.arange(d, N + 1, d) // d)
a5 = sig[1:]
small = Counter(s for s, c in ctk.cores_upto(5, 60))
assert all(int(a5[m]) == small[m] for m in range(61))
C = {s: np.array([int(a5[m]) % 5 if m % 5 == s else 0 for m in range(T + 1)], dtype=np.int64) for s in range(4)}
memo = {}
def prodC(res):
    if res not in memo:
        memo[res] = C[res[0]] if len(res) == 1 else np.convolve(prodC(res[:-1]), C[res[-1]])[:T + 1] % 5
    return memo[res]
def keep(c, filt):
    if filt == "r5": return c[0] != 0 and c[1] == 0
    if filt == "kp": return c[0] != 4
    if filt == "kp5": return c[0] != 4 and c[1] == (4 - c[0]) % 5 and c[2] == 0
    return True
tot_cls = tot_ex = 0
for line in open("k55/vint_alljobs.txt"):
    i, name, con, filt = line.split()
    CON = [[int(a) for a in r.split(",")] for r in con.split(";")]
    nb = len(CON[0])
    fib = defaultdict(lambda: np.zeros(T + 1, dtype=np.int64))
    for l in itertools.product(range(4), repeat=nb):
        cls = tuple(sum(a * b for a, b in zip(r, l)) % 5 for r in CON)
        if keep(cls, filt): fib[cls] = (fib[cls] + prodC(l)) % 5
    ex = [c for c, v in fib.items() if v.any()]
    tot_cls += len(fib); tot_ex += len(ex)
    print(f"{i:>2} {name:4s} {con}: classi di A0 con nodi di X' {len(fib)}, escluse per conteggio {len(ex)}"
          + ("" if len(ex) == len(fib) else f"; NON escluse: {sorted(set(fib) - set(ex))[:6]}"))
print(f"\ntotale: classi {tot_cls}, escluse per conteggio {tot_ex}, restano {tot_cls - tot_ex}")
