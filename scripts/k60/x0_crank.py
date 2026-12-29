"""k60: crank mod 5 senza scelte su X0(M) = [q^M] E5^6/E1^7, modello
X0(M) = {(k, R, T): k 5-nucleo, R partizione, T 5-upla di partizioni «a minimo nullo» (nessuna taglia di parte compare
in tutti e cinque i componenti), |k|+|R|+|T| = M}, perché E5/E1^5 = Π_n (1-q^{5n})/(1-q^n)^5 e il fattore di n conta
le 5-uple di molteplicità con minimo 0 (togliere la diagonale (d,...,d), d = min, è la biiezione Q <-> (T, π), |Q| = |T|+5|π|).
Statistica: T ≠ ∅ -> statistica di rotazione di T (la rotazione è libera: T costante e a minimo nullo => T = ∅);
T = ∅ -> t_stat(k, R) del Teorema B. Controlli: |X0(M)| = x0(M); la biiezione diagonale ricontata; classi uguali."""
import sys
sys.path.insert(0, "k51")
from bcrank import t_stat, rot_stat, ctk
from functools import lru_cache
from collections import Counter
def tuples5(w):          # tutte le 5-uple di partizioni di peso totale w
    def rec(i, rem):
        if i == 4:
            for p in ctk.parts(rem): yield (tuple(p),)
            return
        for a in range(rem+1):
            for p in ctk.parts(a):
                for rest in rec(i+1, rem-a): yield (tuple(p),) + rest
    yield from rec(0, w)
def min0(T):
    sets = [Counter(c) for c in T]
    return not any(all(s[n] > 0 for s in sets) for n in sets[0])
def diag(Q):             # Q -> (T, π)
    sets = [Counter(c) for c in Q]
    d = {n: min(s[n] for s in sets) for n in sets[0]}
    T = tuple(tuple(sorted([n for n, m in s.items() for _ in range(m - d.get(n, 0))], reverse=True)) for s in sets)
    pi = tuple(sorted([n for n, m in d.items() for _ in range(m)], reverse=True))
    return T, pi
if __name__ == "__main__":
    # (1) biiezione diagonale: conteggio
    for w in range(0, 9):
        alls = list(tuples5(w)); img = Counter(diag(Q) for Q in alls)
        okb = all(v == 1 for v in img.values()) and all(min0(T) for T, _ in img) and all(sum(map(sum, T)) + 5*sum(p) == w for T, p in img)
        print(f"w={w}: 5-uple {len(alls)}, diag iniettiva e a minimo nullo: {okb}, T non vuote {sum(1 for T,_ in img if any(T))}", flush=True)
    for M in map(int, sys.argv[1:]):
        cnt = [0]*5; tot = 0
        Tw = {w: [T for T in tuples5(w) if min0(T)] for w in range(M+1)}
        for s, c in ctk.cores_upto(5, M):
            k = ctk.from_abacus(list(c), [()]*5, 5)
            for r in range(M - s + 1):
                for R in ctk.parts(r):
                    for T in Tw[M - s - r]:
                        t = rot_stat(T) if any(T) else t_stat(k, R)
                        cnt[t] += 1
        print(f"M={M}: |X0| = {sum(cnt)}, classi {cnt}, equidistribuita: {len(set(cnt)) == 1}", flush=True)
