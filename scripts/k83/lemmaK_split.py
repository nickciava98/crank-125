"""Controllo delle due identità T1, T2 in cui si spezza il Lemma K (lean-pi/PIANO-K.md), interi esatti fino a q^M."""
import sys
M = int(sys.argv[1]) if len(sys.argv) > 1 else 600
def mul(a, b):
    c = [0] * (M + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(M + 1 - i):
                c[i + j] += x * b[j]
    return c
def inv(a):
    b = [0] * (M + 1); b[0] = 1
    for n in range(1, M + 1):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1) if a[k])
    return b
def prodf(es):
    p = [0] * (M + 1); p[0] = 1
    for e in es:
        q = p[:]
        for i in range(e, M + 1): q[i] -= p[i - e]
        p = q
    return p
def shift(a, s): return [0] * s + a[:M + 1 - s]
E25 = prodf(range(25, M + 1, 25))
G = inv(prodf([n for n in range(5, M + 1, 5) if (n // 5) % 5 in (1, 4)]))
H = inv(prodf([n for n in range(5, M + 1, 5) if (n // 5) % 5 in (2, 3)]))
Gi, Hi = inv(G), inv(H)
E2 = mul(E25, E25)
def T(a):
    t = [0] * (M + 1)
    for k in range(1, M + 1):
        s = 1 if k % 5 == a else (-1 if k % 5 == 5 - a else 0)
        if s:
            for nu in range(1, M // k + 1):
                if nu % 5: t[k * nu] += s
    return t
add = lambda *xs: [sum(v) for v in zip(*xs)]
neg = lambda a: [-v for v in a]
R1 = mul(E2, add(shift(mul(mul(G, G), Hi), 1), shift(G, 2), shift(H, 3)))
R2 = mul(E2, add(shift(G, 2), neg(shift(H, 3)), shift(mul(mul(H, H), Gi), 4)))
d1 = sum(1 for x, y in zip(T(1), R1) if x != y); d2 = sum(1 for x, y in zip(T(2), R2) if x != y)
bad = mul(E2, add(shift(G, 2), shift(H, 3), shift(mul(mul(H, H), Gi), 4)))  # segno sbagliato su q^3 H
d3 = sum(1 for x, y in zip(T(2), bad) if x != y)
print(f"fino a q^{M}: T1 discordanze {d1}, T2 discordanze {d2}; controllo negativo (T2 con +q^3 H): {d3}")
