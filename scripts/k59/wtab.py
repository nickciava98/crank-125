"""W_b[j] = [y^j] prod_i P(w^(b_i) y) in F_P for every multiset b of size t from F_t (both primes of reps_<t>_<n>.npz).
Output wtab_<t>_<n>.npz: B (multisets, sorted), W1, W2.   Usage: wtab.py t n"""
import sys, os, itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
t, n = int(sys.argv[1]), int(sys.argv[2])
J = n // t
Z = np.load(os.path.join(HERE, f"reps_{t}_{n}.npz"))
PR, GS = [int(x) for x in Z["PR"]], [int(x) for x in Z["GS"]]
pm = [1] + [0] * J
for k in range(1, J + 1):
    for i in range(k, J + 1): pm[i] += pm[i - k]
B = list(itertools.combinations_with_replacement(range(t), t))
out = {}
for name, P, g in zip(("W1", "W2"), PR, GS):
    f = [np.array([pm[m] * pow(g, (x * m) % t, P) % P for m in range(J + 1)], dtype=np.int64) for x in range(t)]
    W = np.zeros((len(B), J + 1), dtype=np.int64)
    pref = {(): np.eye(1, J + 1, dtype=np.int64)[0]}
    for i, b in enumerate(B):
        k = len(b)
        while b[:k] not in pref: k -= 1
        acc = pref[b[:k]]
        for q in range(k, t):
            acc = np.convolve(acc, f[b[q]])[:J + 1] % P
            pref[b[:q + 1]] = acc
        W[i] = acc
        if len(pref) > 200000: pref = {(): pref[()]}
    out[name] = W
np.savez(os.path.join(HERE, f"wtab_{t}_{n}.npz"), B=np.array(B, dtype=np.int8), **out)
print(f"t={t} n={n}: {len(B)} multisets", flush=True)
