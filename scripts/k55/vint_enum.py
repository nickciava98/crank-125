"""k55: V intermedi (RN-002 del giro 54). Per ogni caso (componenti, V minimale) elenca i sottospazi V di F_5^nb
con V_min < V < F_5^nb (strettamente), a meno delle permutazioni delle posizioni dei rho in AGL(1,5) che fissano J.
Stampa righe 'caso|CON|filtro' per kstabc2.py (le prime righe di CON sono quelle di V_min, nell'ordine del filtro)."""
import itertools, sys

P = 5


def rref(rows):
    m = [list(r) for r in rows]
    out = []; col = 0; nc = len(m[0]) if m else 0
    for col in range(nc):
        piv = next((r for r in m if r[col] % P), None)
        if piv is None: continue
        inv = pow(piv[col], P - 2, P)
        piv = [v * inv % P for v in piv]
        m = [r for r in m if r is not piv and r != piv]
        m = [[(a - r[col] * b) % P for a, b in zip(r, piv)] for r in m]
        out = [[(a - r[col] * b) % P for a, b in zip(r, piv)] for r in out]
        out.append(piv)
        m = [r for r in m if any(r)]
    return tuple(sorted(tuple(r) for r in out))


def cases():
    # (nome, nb, posizioni dei rho (None per kappa'), V_min, filtro)
    yield "r4", 4, [0, 1, 2, 3], [[1, 1, 1, 1], [0, 1, 2, 3]], "all"
    yield "r5", 5, [0, 1, 2, 3, 4], [[1, 1, 1, 1, 1], [0, 1, 2, 3, 4]], "r5"
    yield "kp4", 5, [None, 0, 1, 2, 3], [[1, 0, 0, 0, 0], [0, 1, 1, 1, 1], [0, 0, 1, 2, 3]], "kp"
    yield "kp5", 6, [None, 0, 1, 2, 3, 4], [[1, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1], [0, 0, 1, 2, 3, 4]], "kp5"


def group(pos, filt):
    # su J = tutti e cinque i rho la classe di A_0 (mu' = 0) e' conservata solo da x -> a x (b = 0)
    J = {p for p in pos if p is not None}
    for a in range(1, 5):
        for b in (range(5) if filt in ("all", "kp") else [0]):
            f = lambda x: (a * x + b) % 5
            if {f(p) for p in J} != J: continue
            # permutazione degli indici dei componenti
            perm = [pos.index(f(p)) if p is not None else i for i, p in enumerate(pos)]
            yield perm


def main():
    for name, nb, pos, vmin, filt in cases():
        G = list(group(pos, filt))
        base = rref(vmin); d0 = len(base)
        comp = []
        for i in range(nb):
            e = [int(j == i) for j in range(nb)]
            if len(rref(list(base) + comp + [e])) > len(rref(list(base) + comp)) if comp else len(rref(list(base) + [e])) > d0: comp.append(e)
        allv = [tuple(sum(a * c[j] for a, c in zip(co, comp)) % P for j in range(nb)) for co in itertools.product(range(P), repeat=len(comp)) if any(co)]
        seen = set(); reps = []
        # sottospazi generati da V_min e 1 o 2 vettori (bastano: codim di V_min <= 3)
        for k in range(1, nb - d0):
            for vs in itertools.combinations(allv, k) if k == 1 else ((u, v) for u in allv for v in allv if u < v):
                V = rref(list(base) + [list(x) for x in vs])
                if not (d0 < len(V) < nb) or V in seen: continue
                orb = set()
                for perm in G:
                    W = rref([[r[perm.index(i)] for i in range(nb)] for r in V])
                    orb.add(W)
                seen |= orb
                reps.append((V, len(orb)))
            if nb - d0 == 2: break
        tot = sum(o for _, o in reps)
        print(f"# {name}: {tot} V intermedi, {len(reps)} classi per AGL(1,5)|J (|G| = {len(G)})", file=sys.stderr)
        for V, o in reps:
            extra = [list(r) for r in V if rref(list(base) + [list(r)]) != base]
            # CON = V_min seguito da righe che completano una base di V
            rows = [list(r) for r in vmin]
            for r in V:
                if len(rref(rows + [list(r)])) > len(rref(rows)): rows.append(list(r))
            con = ";".join(",".join(map(str, r)) for r in rows)
            print(f"{name}|{con}|{filt}|{o}")


main()
