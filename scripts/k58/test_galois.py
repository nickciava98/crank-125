"""RN-002 (adversarial review, giro 57): test of the branches that decide 343 with a0 != 0, which the positive control at 125 does
not reach (there every true zero has a0 = 0).
(A) Layout of H: for random a0 != 0 and random alpha (alpha_{i0} != 0 included), the row H[alpha_index(alpha)] equals
    T_a computed directly for a = a0 + t*alpha (one call of cores_t per a).
(B) Galois identity used for the slice and the orbit representatives: for k = 1 + t h and for k in {2..t-1},
    V_g(k a, k b) = V_{g^k}(a, b), where V_g(a, b) = sum_j T_a[j] P_b[j] with the primitive t^2-root g.
    With (A), (B) shows that x -> x + h(a0, b0) and (a0, b0) -> (k a0, k b0) map zeros to zeros in the code as run.
Usage: test_galois.py t n ntrials"""
import sys, random
import numpy as np
from gparams import Params
ARGS = sys.argv
t, n, ntr = int(ARGS[1]), int(ARGS[2]), int(ARGS[3])
E = Params(t, n)
T2 = t * t; P = E.PRIMES[0]
g, pm = E.setup(P)
random.seed(11)


T_of = E.T_of


def V(a, b, gg):
    T = T_of(a, P, gg)
    return int(np.dot(T.astype(object), E.P_of(b, P, gg, pm, {}).astype(object)) % P)


okA = okB = 0
for trial in range(ntr):
    a0 = tuple(random.randrange(t) for _ in range(t - 1))
    if not any(a0): a0 = (1,) + a0[1:]
    H = E.H_of(a0, P, g)
    for _ in range(3):
        al = tuple(random.randrange(t) for _ in range(t - 1))
        a = tuple((x + t * y) % T2 for x, y in zip(a0, al))
        assert (H[E.alpha_index(al)] % P == T_of(a, P, g) % P).all(), ("layout", a0, al)
        okA += 1
    a = tuple((x + t * random.randrange(t)) % T2 for x in a0)
    b = tuple(sorted(random.randrange(T2) for _ in range(t)))
    for k in [1 + t * random.randrange(1, t), random.randrange(2, t)]:
        lhs = V(tuple(k * x % T2 for x in a), tuple(sorted(k * x % T2 for x in b)), g)
        rhs = V(a, b, pow(g, k, P))
        assert lhs == rhs, ("galois", a, b, k, lhs, rhs)
        okB += 1
    print(f"  trial {trial}: a0={a0} OK", flush=True)
print(f"t={t} n={n}: layout checks {okA} OK, Galois identities {okB} OK")
