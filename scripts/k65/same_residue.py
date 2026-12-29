"""k65: i 130 programmi riusciti hanno tutti lo STESSO residuo (come insieme, peso per peso fino a 19), cioè R₁."""
import pickle, numpy as np, peel
r = pickle.load(open('search_A_14_19.pkl', 'rb'))
D = pickle.load(open('data_A_19.pkl', 'rb'))
seqs = sorted({s for s, f, sz, nh, nc, ex in r if ex})
ref = {w: peel.pieces(D[w][0], (2,)) for w in D}
same = all(all((peel.pieces(D[w][0], s) == ref[w]).all() for w in D) for s in seqs)
print(f"programmi riusciti: {len(seqs)}; residuo identico a quello di (g2,) a ogni peso ≤ 19: {same}")
print("sequenze riuscite senza g2 né g4:", [s for s in seqs if 2 not in s and 4 not in s])
