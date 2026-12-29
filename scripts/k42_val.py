#!/usr/bin/env python3
# Validazione bin-per-bin del leaf di k42_depth2.c / k43_depth2_dft.c (accoglie RN-001,
# adversarial review giro 49): reimplementa in Python indipendente il 5-quoziente (convenzione
# ctk.abacus), il rank di Dyson e garvan_c3 dei componenti, la cella garvan25 e gli 8
# candidati; confronta l'istogramma congiunto cand x cella x valore col dump del binario
# k42_depth2 a n=24 e n=49. 0 mismatch = leaf (rank/gc3/quoziente/cella) corretto, non solo
# le taglie del quoziente (quello lo fa k39_valm.py).
# Uso: python3 k42_val.py
import os, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "toolkit"))
import ctk

HERE = os.path.dirname(os.path.abspath(__file__))

def abaco_quo(lam, t=5):
    B = len(lam) + (-len(lam)) % t
    if B == 0: B = t
    L = list(lam) + [0]*(B-len(lam))
    beta = [L[i] + (B-1-i) for i in range(B)]
    run = [sorted([b//t for b in beta if b % t == r], reverse=True) for r in range(t)]
    return [list(x for x in (lv-(len(run[r])-1-j) for j, lv in enumerate(run[r])) if x > 0) for r in range(t)]

def rank(mu): return (mu[0]-len(mu)) if mu else 0

def gc3(mu):
    L = len(mu)
    T = sum((mu[j-1]-j)*((mu[j-1]-j)//5) for j in range(1, L+1))
    d = [0]*5
    for j in range(1, L+1): d[(mu[j-1]-j) % 5] += 1
    dummy = {}
    for k in range(1, 6):
        x = -L-k; dummy[x % 5] = x//5
    C = sum(i*(d[i]*(d[i]+1)//2+d[i]*dummy[i]) for i in range(1, 5))
    return (T-C) % 5

def rvec5(mu):
    r = [0]*5
    for i, p in enumerate(mu, 1):
        for j in range(1, p+1): r[(j-i) % 5] += 1
    return r

def cands(lam):
    Q = abaco_quo(lam)
    t = [0]*8
    t[0] = rank(Q[0]) % 5
    t[1] = sum(rank(Q[k]) for k in range(5)) % 5
    t[2] = sum(k*rank(Q[k]) for k in range(5)) % 5
    t[3] = sum(gc3(Q[k]) for k in range(5)) % 5
    t[4] = gc3(Q[0])
    t[5] = sum((2*rvec5(Q[k])[1]-rvec5(Q[k])[2]+rvec5(Q[k])[3]-2*rvec5(Q[k])[4]) for k in range(5)) % 5
    t[6] = sum(k*gc3(Q[k]) for k in range(5)) % 5
    t[7] = (gc3(Q[0])+2*gc3(Q[1])) % 5
    return t

def check(n):
    H = {}
    for lam in ctk.parts(n):
        cell = ctk.garvan25(lam); ci = cell[0]*5+cell[1]
        t = cands(lam)
        for a in range(8):
            H[(a, ci, t[a])] = H.get((a, ci, t[a]), 0)+1
    out = subprocess.run([os.path.join(HERE, "k42_depth2"), str(n), "dump"],
                         capture_output=True, text=True, cwd=HERE)
    cd = {}
    for line in out.stdout.splitlines():
        a, C, v, ct = line.split(); cd[(int(a), int(C), int(v))] = int(ct)
    keys = set(H) | set(cd)
    bad = sum(1 for k in keys if H.get(k, 0) != cd.get(k, 0))
    print(f"n={n}: {len(keys)} bin (cand x cella x valore), {bad} mismatch C vs Python")
    return bad

if __name__ == "__main__":
    tot = sum(check(n) for n in (24, 49))
    print("ESITO:", "PASS (0 mismatch)" if tot == 0 else f"FAIL ({tot} mismatch)")
    sys.exit(0 if tot == 0 else 1)
