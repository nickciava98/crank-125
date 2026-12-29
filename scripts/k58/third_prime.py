"""RN-001 (adversarial review, giro 57): the zeros of pair_exact2 that vanish in both primes are re-tested in a third prime and,
if still zero, decided exactly in Z[zeta_{t^2}] (integer T_a and P_b, reduction modulo the cyclotomic polynomial).
Usage: third_prime.py t n pe2.pkl"""
import sys, os, subprocess, pickle
import numpy as np
from gparams import Params
ARGS = sys.argv
t, n = int(ARGS[1]), int(ARGS[2]); R = pickle.load(open(ARGS[3], "rb"))
E = Params(t, n)
T2 = t * t; J = n // t
zs = [(a0, al, b) for a0, b0, ntest, nc, zeros in R for al, b in zeros]
if len(ARGS) > 4:                              # control mode: a random sample of the zeros
    import random; random.seed(3); zs = random.sample(zs, min(int(ARGS[4]), len(zs)))
print(f"representatives {len(R)}, lifts {sum(r[2] for r in R)}, zeros in both primes {len(zs)}")
if zs:
    P3 = E.PRIMES[2]                           # different from the two primes of pair_exact2
    g3, pm3 = E.setup(P3); left = []
    for a0, al, b in zs:
        a = tuple((x + t * y) % T2 for x, y in zip(a0, al))
        T = E.T_of(a, P3, g3)
        if int(np.dot(T.astype(object), E.P_of(b, P3, g3, pm3, {}).astype(object)) % P3) == 0: left.append((a, b))
    print(f"third prime P={P3}: still zero {len(left)} (to be decided exactly in Z[zeta]): {left[:10]}")
