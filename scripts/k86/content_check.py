"""Riga 7, giro 79: controllo da zero degli enunciati di Pi/Garvan1.lean.
(1) 5 r_k(λ) = |λ| + Σ_a (5[(k+4) mod 5 < a] − a) n_a      (forma del Lean, B = 5m perle)
(2) la stessa con ε dell'articolo: 5 r_k = |λ| + Σ_q ε(q−k) n_q, ε = (2,1,0,−1,−2)
(3) c1 = 2r1 − r2 + r3 − 2r4 = −n0 + n1 + n3 − n4 (interi esatti)
(4) r_k(λ) = r_k(κ) + w  (κ il 5-nucleo, w il 5-peso)
r_k = #celle (i,j) con j − i ≡ k (mod 5); perle β_i = λ_i + B − 1 − i, i < B, B = 5m ≥ ℓ(λ).
"""
import sys
def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in parts(n - k, k): yield (k,) + r
def rvec(lam):
    r = [0]*5
    for i, L in enumerate(lam):
        for j in range(L): r[(j - i) % 5] += 1
    return r
def charges(lam, m):
    B = 5*m; lam = list(lam) + [0]*(B - len(lam))
    beads = [lam[i] + B - 1 - i for i in range(B)]
    return [sum(1 for b in beads if b % 5 == a) - m for a in range(5)], beads
def core_weight(lam, m):
    n, beads = charges(lam, m)
    B = 5*m
    w = 0
    for a in range(5):
        lv = sorted(b // 5 for b in beads if b % 5 == a)
        w += sum(x - i for i, x in enumerate(lv))
    return n, w
def core_from_charges(n, m):
    B = 5*m
    beads = sorted([a + 5*j for a in range(5) for j in range(m + n[a])], reverse=True)
    return [b - (B - 1 - i) for i, b in enumerate(beads)]
def main():
    eps = [2, 1, 0, -1, -2]
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    bad = [0]*4; tot = 0; neg = 0
    for n in range(N + 1):
        for lam in parts(n):
            m = (len(lam) + 4)//5 + (1 if len(lam) % 5 == 0 and len(lam) else 0)  # varia m: anche una perla in più
            for mm in (max(1, (len(lam)+4)//5), max(1, (len(lam)+4)//5) + 1):
                tot += 1
                ch, w = core_weight(lam, mm)
                r = rvec(lam)
                for k in range(5):
                    if 5*r[k] != n + sum((5*(1 if (k+4) % 5 < a else 0) - a)*ch[a] for a in range(5)): bad[0] += 1
                    if 5*r[k] != n + sum(eps[(q - k) % 5]*ch[q] for q in range(5)): bad[1] += 1
                    if 5*r[k] != n + sum(eps[(k - q) % 5]*ch[q] for q in range(5)): neg += 1
                if 2*r[1] - r[2] + r[3] - 2*r[4] != -ch[0] + ch[1] + ch[3] - ch[4]: bad[2] += 1
                kap = core_from_charges(ch, mm)
                kap = [x for x in kap if x > 0]
                rk = rvec(kap)
                if any(r[k] != rk[k] + w for k in range(5)) or sum(kap) + 5*w != n: bad[3] += 1
    print(f"n <= {N}: {tot} coppie (partizione, numero di perle); discordanze (1)..(4) = {bad}; controllo negativo (eps riflesso): {neg} discordanze")

if __name__ == '__main__':
    main()
