"""Controllo di Pi.model_equi (lean-pi/Pi/Model.lean) dalle definizioni del Lean, in un secondo modo:
conteggio diretto delle tuple (q, p, c, k, m) pesate con p(q.2), per classe di L = alpha*Q(c) + j*Q(m) mod 5.
Atteso: classi uguali per K = 2, 3, 4 mod 5 (teorema); controllo negativo: K = 0, 1 mod 5 (classi diverse)."""
import itertools, sys
from functools import lru_cache

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14

def parts(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for i in range(k, n + 1):
            p[i] += p[i - k]
    return p
P = parts(KMAX + 1)

def size2(c):
    c1, c2, c3, c4 = c
    return 5 * ((c1 + c2 + c3 + c4) ** 2 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4)
lin = lambda c: c[0] + 2 * c[1] + 3 * c[2] + 4 * c[3]
quad = lambda c: c[0] + 4 * c[1] + 9 * c[2] + 16 * c[3]

B = 9
cores = {}
for c in itertools.product(range(-B, B + 1), repeat=4):
    s = size2(c)
    if s % 2 == 0 and 0 <= s // 2 <= 5 * KMAX + 4:
        cores.setdefault(s // 2, []).append(c)
# controllo del box: il numero dei 5-nuclei di n e' [q^n] E(q^5)^5/E(q)
def core_count(N):
    # E(q^5)^5 / E(q) fino a q^N
    e = [0] * (N + 1)
    # E(q) coefficients via pentagonal
    E1 = [0] * (N + 1)
    k = 0
    while True:
        done = True
        for kk in ([k, -k] if k else [0]):
            g = kk * (3 * kk - 1) // 2
            if g <= N:
                E1[g] += (-1) ** abs(kk); done = False
        if done and k > 0: break
        k += 1
    E5 = [0] * (N + 1)
    for i, v in enumerate(E1):
        if 5 * i <= N: E5[5 * i] = v
    num = [1] + [0] * N
    for _ in range(5):
        num = [sum(num[i] * E5[n - i] for i in range(n + 1)) for n in range(N + 1)]
    inv = [0] * (N + 1)
    inv[0] = 1
    for n in range(1, N + 1):
        inv[n] = -sum(E1[i] * inv[n - i] for i in range(1, n + 1))
    return [sum(num[i] * inv[n - i] for i in range(n + 1)) for n in range(N + 1)]
cc = core_count(5 * KMAX + 4)
assert all(len(cores.get(n, [])) == cc[n] for n in range(5 * KMAX + 5)), "box troppo piccolo"

@lru_cache(None)
def neck(k):
    out = []
    for m in itertools.product(range(k + 1), repeat=5):
        if sum(m) == k and 0 in m and sum(i * m[i] for i in range(5)) % 5 == 0:
            out.append(sum(i * i * m[i] for i in range(5)) % 5)
    return out

def divisors(t):
    return [d for d in range(1, t + 1) if t % d == 0]

def model_count(K, a, j):
    N = [0] * 5
    for q1 in range(K + 1):
        q2 = K - q1
        for p1 in range(5 * q1 + 5):
            p2 = 5 * q1 + 4 - p1
            if p2 % 5 == 0: continue
            for c in cores.get(p1, []):
                if (lin(c) - p1) % 5: continue
                for k in divisors(p2):
                    for wb in neck(k):
                        N[(a * quad(c) + j * wb) % 5] += P[q2]
    return N

bad = 0; neg = 0; ok = 0
for K in range(KMAX + 1):
    for a in range(1, 5):
        for j in range(1, 5):
            N = model_count(K, a, j)
            eq = len(set(N)) == 1
            if K % 5 in (2, 3, 4):
                ok += eq; bad += not eq
            else:
                neg += not eq
            if a == 1 and j == 1:
                print(f"K={K:2d} (alpha,j)=(1,1) classi {N} {'uguali' if eq else 'diverse'}")
print(f"K <= {KMAX}: classi uguali in {ok} casi con K = 2,3,4 mod 5, discordanze {bad}; "
      f"controllo negativo K = 0,1 mod 5: classi diverse in {neg} casi su {16 * sum(1 for K in range(KMAX+1) if K % 5 in (0,1))}")
