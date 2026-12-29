# Punto 4, Teorema Q: illustrazione sul crank GKS letto sulla parola (K di l33), che e' regolare.
# Automa che legge la parola da destra: stato (k mod 5, r mod 5, acc mod 5), con k le parti chiuse, r la corsa di 1
# corrente, acc la somma di h sulle parti chiuse; uscita acc + (contributo della corsa come parti 1) + B(k + r).
# 1) controllo: l'uscita dell'automa = K(w) su tutto W_n, n <= 16 (seconda via: formula diretta);
# 2) conteggi esatti (R ridotto sulla base 1, z, z^2, z^3 con coefficienti interi esatti)
# 2') conteggi esatti N_n[stato] (interi) per n <= 5*60+4 e R_{5k+4}(zeta^j) = sum_W zeta^{j K}; stima della crescita
#    |R_{5k+4}|^(1/k) e confronto con le ordinate (sum_P zeta^{j kappa} = 0, controllo l33).
import sys
import numpy as np
sys.path.insert(0, '.')
from l26_feat import comps
from l33_krev import K, H, BB


def step(st, c):
    k, r, acc = st
    if c == '2':
        return ((k + 1) % 5, 0, (acc + H[(r + 2 - (k + 1)) % 5]) % 5)
    return (k, (r + 1) % 5, acc)


def out(st):
    k, r, acc = st
    ones = sum(H[(1 - (k + i)) % 5] for i in range(1, r + 1))
    return (acc + ones + BB[(k + r) % 5]) % 5


def run(w):
    st = (0, 0, 0)
    for c in reversed(w):
        st = step(st, c)
    return out(st)


if __name__ == '__main__':
    for n in range(1, 17):
        assert all(run(w) == K(w) for w in comps(n)), n
    print('automa = K su W_n, n <= 16: OK')
    S = [(k, r, a) for k in range(5) for r in range(5) for a in range(5)]
    ix = {s: i for i, s in enumerate(S)}
    T1 = np.zeros((125, 125), dtype=object); T2 = np.zeros((125, 125), dtype=object)
    for s in S:
        T1[ix[step(s, '1')], ix[s]] += 1; T2[ix[step(s, '2')], ix[s]] += 1
    o = np.array([out(s) for s in S])
    N = [np.zeros(125, dtype=object), None]
    N[0][ix[(0, 0, 0)]] = 1
    N[1] = T1.dot(N[0])
    for n in range(2, 5 * 60 + 5):
        N.append(T1.dot(N[n - 1]) + T2.dot(N[n - 2]))
    z = np.exp(2j * np.pi / 5)
    for j in (1, 2):
        prev = None
        for k in (0, 1, 2, 5, 10, 20, 30, 40, 50, 60):
            n = 5 * k + 4
            cnt = np.zeros(5, dtype=object)
            for i in range(125):
                cnt[o[i]] += N[n][i]
            d = [cnt[(r * pow(j, -1, 5)) % 5] - cnt[(4 * pow(j, -1, 5)) % 5] for r in range(4)]  # esatti
            R = sum(float(d[r]) * z ** r for r in range(4))
            print('j =', j, 'n =', n, 'classi di K su W_n:', list(cnt) if n < 30 else '', '|R| = %.4e' % abs(R),
                  ('|R|^(1/k) = %.5f' % abs(R) ** (1 / k)) if k else '')
