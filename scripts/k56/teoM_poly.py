"""k56, Teorema M (prova, parte finita). Per un multinsieme M di 5 residui mod 5 sia M' = M + {0} (il fattore 1/E(x)
dei 5-nuclei), e'_b le molteplicita', K = max e'_b, g(z) = 1 - z - z^2 e
  N_M(z) = prod_b g(w^b z)^(K - e'_b)  in Z[w][z], w = e^(2 pi i/5).
Criterio (dimostrato nelle note): b.m e' equidistribuita mod 5 su P_n per ogni n = 24 (mod 25) sse i coefficienti di
N_M in grado = 4 (mod 5) sono nulli in Q(w). Elementi di Z[w] come vettori in Z[y]/(y^5-1): nullo sse costante.
Confronto con la lista numerica di mset_gf.py."""
import itertools


def pmul(A, B):
    C = [[0] * 5 for _ in range(len(A) + len(B) - 1)]
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            for u in range(5):
                if a[u]:
                    for v in range(5):
                        if b[v]:
                            C[i + j][(u + v) % 5] += a[u] * b[v]
    return C


def gpoly(b):  # g(w^b z) = 1 - w^b z - w^{2b} z^2
    P = [[0] * 5 for _ in range(3)]
    P[0][0] = 1
    P[1][b % 5] -= 1
    P[2][(2 * b) % 5] -= 1
    return P


def is_zero(c):
    return len(set(c)) == 1


good = []
for M in itertools.combinations_with_replacement(range(5), 5):
    e = [M.count(b) for b in range(5)]
    e[0] += 1
    K = max(e)
    N = [[1, 0, 0, 0, 0]]
    for b in range(5):
        for _ in range(K - e[b]):
            N = pmul(N, gpoly(b))
    if all(is_zero(N[k]) for k in range(4, len(N), 5)):
        good.append(M)
print("multinsiemi che soddisfano il criterio:", len(good))
for M in good:
    print("  ", M)
num = [l.split("multinsieme ")[1].split(" equi")[0] for l in open(__file__.rsplit("/", 1)[0] + "/mset_gf_out") if l.startswith("multinsieme")]
num = [tuple(int(v) for v in s.strip("()").split(",")) for s in num]
print("uguale alla lista numerica (GF fino a NMAX):", sorted(num) == sorted(good))
# controllo dell'identita' prod_b g(w^b z) = 1 - 11 z^5 - z^10
N = [[1, 0, 0, 0, 0]]
for b in range(5):
    N = pmul(N, gpoly(b))
print("prod_b g(w^b z) =", [(k, c[0] - c[1]) for k, c in enumerate(N) if not is_zero(c)], "(atteso 1 - 11 z^5 - z^10)")
