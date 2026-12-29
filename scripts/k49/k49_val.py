"""k49: validazione del dump di k49_gks2 a n = 24 contro ctk (cella garvan25, abaco dei componenti, kap e mu)."""
import sys
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk
bad = 0; n = 0
for line in open(sys.argv[1]):
    parts = line.split(); lam = [int(x) for x in parts[0].split(",")]; cell = int(parts[1]); y = list(map(int, parts[2:]))
    c1, c2 = ctk.garvan25(lam)
    _, Q = ctk.abacus(lam, 5)
    exp = []
    for k in range(5):
        d, R2 = ctk.abacus(list(Q[k]), 5)
        exp.append((4*d[0] + d[1] + d[3] + 4*d[4]) % 5)
    for k in range(5):
        d, R2 = ctk.abacus(list(Q[k]), 5)
        exp.append(sum(r * sum(R2[r]) for r in range(5)) % 5)
    if cell != 5*c1 + c2 or exp != y: bad += 1
    n += 1
print(f"n=24: {n} partizioni, discordanze C vs ctk: {bad}")
