"""Control: the CC survivors of the reduced input (cc5_surv.pkl) are, up to Galois (k in F_t^*) and conjugation, the same
base pairs as the k58 run on the full level-t list (k58/cc5s_surv.pkl), t = 5, n = 124."""
import pickle, os
t = 5
HERE = os.path.dirname(os.path.abspath(__file__))
def canon(a, b):
    out = []
    for conj in (False, True):
        full = [0] + list(a)
        if conj:
            r = [(-x) % t for x in reversed(full)]
            full = [(x - r[0]) % t for x in r]
        for k in range(1, t):
            out.append((tuple(k * x % t for x in full[1:]), tuple(sorted(k * x % t for x in b))))
    return min(out)
mine = {canon(s[0], s[1]) for s in pickle.load(open(os.path.join(HERE, "cc5_surv.pkl"), "rb"))}
ref = {canon(s[0], s[1]) for s in pickle.load(open(os.path.join(HERE, "..", "..", "k58", "cc5s_surv.pkl"), "rb"))}
print(f"orbits surviving CC: reduced input {len(mine)}, k58 full input {len(ref)}, equal: {mine == ref}")
