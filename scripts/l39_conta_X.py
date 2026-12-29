# Punto 4: |X_n| dalla forma delle orbite (Lemma X) contro il conteggio diretto di l35.
# Per J >= 2 il pre ordinato e' f_1 2 f_2 2 ... f_{J-1} 2 con f_1 in {111, 12, 21}, al piu' un 21 subito dopo un f_1
# in {111, 12}, poi solo 111: e = -inf (pre = 1112), 0 (pre = 122), 1 (finisce con 21), 3 (finisce con 111).
# Il post e' Phi(pi) con pi |- 5(k - J + 1); c = numero di 1 di pi, d = (parte minima >= 2) - 2 - c (+inf se manca).
import sys
sys.path.insert(0, '.')
from l38_classi_S import predicted, INF
from l26_feat import comps


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, m), 0, -1):
        for r in parts(n - p, p):
            yield (p,) + r


def phi(pi):
    return '1' * pi.count(1) + ''.join('2' + '1' * (p - 2) for p in sorted(x for x in pi if x >= 2))


def pres(L):
    out = []
    for f1 in ('111', '12', '21'):
        for mid in ([''] if f1 == '21' else ['', '21']):
            r = L - 1 - (1 if mid else 0)
            if r < 0:
                continue
            out.append(f1 + '2' + (mid + '2' if mid else '') + '1112' * r)
    return out


if __name__ == '__main__':
    for n in (9, 14, 19, 24, 29, 34):
        k = (n - 4) // 5
        X = 0
        for J in range(1, k + 2):
            P = [''] if J == 1 else pres(J - 1)
            for pre in P:
                for pi in parts(5 * (k - J + 1)):
                    S = predicted(pre, phi(pi))
                    if S:
                        X += 5 - len(S)
        print('n =', n, '|X_n| dalla formula =', X, flush=True)
