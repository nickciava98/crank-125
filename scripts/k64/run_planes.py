import ast, numpy as np, planes as P
L80 = [a * 5 ** 9 + b * 625 + e for a, b, e in (ast.literal_eval(l) for l in open('../k62/common_14_19_24.txt'))]
for N in (119, 244):
    Z = P.load(N)
    zs = set(np.nonzero(Z)[0].tolist())
    print(f"N = {N}: |Z| = {len(zs)}, delle 80 forme di C125 in Z: {sum(x in zs for x in L80)}")
    # struttura di Z: dimensione dello span, quante rette
    D = np.array([P.digits(x) for x in sorted(zs)])
    def normal(d):
        nz = next(v for v in d if v); inv = pow(int(nz), -1, 5)
        return tuple(int(v) * inv % 5 for v in d)
    L = {normal(r) for r in D}
    print("  rette in Z:", len(L))
    tot = 0
    for L0 in L80:
        pl = P.planes(Z, L0)
        tot += len(pl)
    print("  coppie (L0 fra le 80, L') con il piano ⟨L0, L'⟩ ⊂ Z:", tot, flush=True)
    # tutti i piani dentro Z
    Ls = sorted(L); planes = set()
    Lset = set(Ls)
    for i, a in enumerate(Ls):
        for b in Ls[i + 1:]:
            ok = all(normal([(x * u + y * v) % 5 for u, v in zip(a, b)]) in Lset
                     for x in range(5) for y in range(5) if (x, y) != (0, 0))
            if ok: planes.add(frozenset(normal([(x * u + y * v) % 5 for u, v in zip(a, b)]) for x in range(5) for y in range(5) if (x, y) != (0, 0)))
    print("  piani contenuti in Z:", len(planes))
    for pl in list(planes)[:10]: print("   ", sorted(pl)[:2])
