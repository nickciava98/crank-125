"""k51: controprova di scomp_big: 125 | p(n) <=> |A_b| + |B| = 0 mod 5, con p(n) mod 125 dal pentagonale (indipendente)."""
import sys
L = int(sys.argv[1]); MOD = 125
p = [0] * (L + 1); p[0] = 1
for n in range(1, L + 1):
    s = 0; k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        if g1 > n: break
        sg = 1 if k % 2 else -1
        s += sg * p[n - g1]
        g2 = k * (3 * k + 1) // 2
        if g2 <= n: s += sg * p[n - g2]
        k += 1
    p[n] = s % MOD
tg = [n for n in range(24, L + 1, 25) if p[n] == 0]
print(f"n = 25K+24 <= {L} con 125 | p(n): {len(tg)}; i primi: {tg[:20]}")
