"""k64: coppie di 5-nuclei (κ'', ρ0) di totale S ≡ 23 (mod 25): il conteggio è ≡ 0 (mod 25) (verificato S ≤ 1300, solo per
questa classe). Pezzi per residuo r = |κ''| mod 5 (e |ρ0| ≡ 3 − r): conteggio di ciascun pezzo mod 25."""
NM = 1300
def mul(a, b, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(min(n+1-i, len(b))): c[i+j] += x*b[j]
    return c
def eul(n, s=1):
    e = [0]*(n+1); e[0] = 1
    for k in range(s, n+1, s):
        for m in range(n, k-1, -1): e[m] -= e[m-k]
    return e
P = [0]*(NM+1); P[0] = 1
for k in range(1, NM+1):
    for m in range(k, NM+1): P[m] += P[m-k]
E5 = eul(NM, 5); C = P[:]
for _ in range(5): C = mul(C, E5, NM)
C2 = mul(C, C, NM)
print("classi S mod 25 con [q^S]C^2 ≡ 0 (mod 25) per ogni S ≤", NM, ":", [r for r in range(25) if all(C2[S] % 25 == 0 for S in range(r, NM+1, 25))])
Cr = [[c if i % 5 == r else 0 for i, c in enumerate(C)] for r in range(5)]
for r in range(5):
    pc = mul(Cr[r], Cr[(3 - r) % 5], NM)
    vals = sorted({pc[S] % 25 for S in range(23, NM+1, 25)})
    print(f"pezzo |κ''| ≡ {r}: residui mod 25 sui totali S ≡ 23 (mod 25): {vals}")
