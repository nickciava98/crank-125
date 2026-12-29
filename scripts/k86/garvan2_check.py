"""Riga 7, giro 79: controllo da zero degli enunciati di Pi/Garvan2.lean, con le definizioni del Lean.
(1) s(λ) = r0 − Σ_i (r_i² − r_i r_{i+1}) = w (5-peso) esattamente;
(2) r_i − r_{i+1} = n_i (i = 0..3), r_4 − r_0 = n_4 (cariche del nucleo, B = 5m perle);
(3) c3 = Σ_{j<ℓ} x_j ⌊x_j/5⌋ − Σ_i i (d_i(d_i+1)/2 + d_i D_i), x_j = λ_{j+1} − j − 1, d_i = #{x_j ≡ i},
    D_i = ⌊y_i/5⌋, y_i ≡ i in [−ℓ−5, −ℓ−1] (lettura dell'articolo di Garvan (3.7)): c3 ≡ Σ_a a|Q_a| (mod 5);
(4) la stessa c3 coincide con toolkit/ctk.py garvan_c3 (implementazione dei giri precedenti) mod 5.
Controllo negativo: la lettura stampata [(m−i−1)/5] dell'ultimo floor."""
import sys
sys.path.insert(0, sys.argv[2] if len(sys.argv) > 2 else '.')
from content_check import parts, rvec, core_weight
import ctk
def quot_sizes(lam, m):
    B = 5*m; l = list(lam) + [0]*(B - len(lam))
    beads = [l[i] + B - 1 - i for i in range(B)]
    out = []
    for a in range(5):
        lv = sorted(b // 5 for b in beads if b % 5 == a)
        out.append(sum(x - i for i, x in enumerate(lv)))
    return out
def c3_lean(lam, printed=False):
    l = len(lam)
    xs = [lam[j] - j - 1 for j in range(l)]
    d = [sum(1 for x in xs if x % 5 == i) for i in range(5)]
    def D(i):
        if printed:
            return (l - i - 1) // 5
        y = [v for v in range(-l - 5, -l) if v % 5 == i][0]
        return y // 5
    return sum(x * (x // 5) for x in xs) - sum(i * (d[i]*(d[i]+1)//2 + d[i]*D(i)) for i in range(5))
if __name__ == '__main__':
    N = int(sys.argv[1])
    bad = [0]*4; neg = 0; tot = 0
    for n in range(N + 1):
        for lam in parts(n):
            tot += 1
            m = max(1, (len(lam) + 4)//5)
            ch, w = core_weight(lam, m)
            r = rvec(lam)
            s = r[0] - sum(r[i]**2 - r[i]*r[(i+1) % 5] for i in range(5))
            if s != w: bad[0] += 1
            if any(r[i] - r[(i+1) % 5] != ch[i] for i in range(5)): bad[1] += 1
            q = quot_sizes(lam, m)
            if (c3_lean(lam) - sum(a*q[a] for a in range(5))) % 5: bad[2] += 1
            if (c3_lean(lam) - ctk.garvan_c3(list(lam), 5)) % 5: bad[3] += 1
            if (c3_lean(lam, True) - sum(a*q[a] for a in range(5))) % 5: neg += 1
    print(f"n <= {N}: {tot} partizioni; discordanze (1)..(4) = {bad}; controllo negativo (floor stampato): {neg} discordanze")
