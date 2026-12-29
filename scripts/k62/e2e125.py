"""k62 (giro 60): prova end-to-end del crank modulo 125 su partizioni VERE di n = 25K + 24 (bersaglio, K ≡ 2, 3, 4 mod 5).
λ = from_abacus(c, Q) per ogni 5-nucleo (cariche c) e 5-upla Q, |c| + 5|Q| = n; cella = ctk.garvan25(λ) calcolata sulla
partizione. Terza coordinata:
- 5 | w = |Q|: Teorema B come in k51/e2e.py (κ'' = γ²(κ), t su (κ'', Q));
- 5 ∤ w: κ' = γ(κ); Q ruotata a μ(Q) = Σ i|Q_i| ≡ 0 (ρ_b); diagonale Q ↔ (T, π) (T a minimo nullo);
  F1 (T con >= 2 taglie): azione σ1 = rotazione del vettore di molteplicità della taglia minima, poi rotazione globale a
     μ ≡ 0; statistica = s tale che x = σ1^s(x*), x* il minimo lessicografico dell'orbita;
  F2 (T di una taglia, quoziente iterato di π non costante a qualche livello): rot_stat del primo quoziente non costante;
  R1' (resto): L = Σ i²·c_i(κ') + Σ i²·m_i (mod 5), m_i = molteplicità della taglia unica nel componente i di T.
Atteso: 125 classi (cella, terza) da p(n)/125; anche la sola parte R1' equidistribuita in ogni cella."""
import sys, os
from collections import Counter
from multiprocessing import Pool
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit"); sys.path.insert(0, R0 + "/scripts/k51")
import ctk, theta_iter as TI
import bcrank as BC

n = int(sys.argv[1]); ALPHA = int(sys.argv[2]) if len(sys.argv) > 2 else 1; J = int(sys.argv[3]) if len(sys.argv) > 3 else 1
cores = {}
for s, c in ctk.cores_upto(5, n):
    k = ctk.from_abacus(list(c), [()] * 5, 5)
    cores.setdefault(s, []).append((list(c), k))
nv2core = {TI.nvec(k): k for S in cores.values() for _, k in S}
gamma = {}
for s, L in cores.items():
    if 5 * s + 4 > n: continue
    for _, k in L:
        for th in TI.thetas(TI.nvec(k)):
            gamma[nv2core[th]] = k
charges_of = {k: c for S in cores.values() for c, k in S}

def tuples(w):
    def rec(i, left):
        if i == 4:
            for p in ctk.parts(left): yield (tuple(p),)
            return
        for a in range(left + 1):
            for p in ctk.parts(a):
                for rest in rec(i + 1, left - a): yield (tuple(p),) + rest
    yield from rec(0, w)

def mu(Q): return sum(i * sum(q) for i, q in enumerate(Q)) % 5
def rot(Q, c): return tuple(Q[(i - c) % 5] for i in range(5))
def canon(Q):
    w = sum(map(sum, Q))
    for c in range(5):
        R = rot(Q, c)
        if mu(R) == 0: return R
    raise ValueError
def mults(Q):
    sizes = sorted({x for q in Q for x in q})
    return {s: [q.count(s) for q in Q] for s in sizes}
def from_mults(M):
    return tuple(tuple(sorted([s for s in M for _ in range(M[s][i])], reverse=True)) for i in range(5))
def diag(Q):
    M = mults(Q); T = {}; pi = []
    for s, v in M.items():
        d = min(v)
        pi += [s] * d
        v2 = [x - d for x in v]
        if any(v2): T[s] = v2
    return T, tuple(sorted(pi, reverse=True))
def sigma1(Tc):
    M = mults(Tc); s0 = min(M); v = M[s0]
    M[s0] = [v[(i - 1) % 5] for i in range(5)]
    return canon(from_mults(M))
def pi_stat(pi):
    R = pi
    while True:
        _, S = ctk.abacus(list(R), 5)
        S = [tuple(x) for x in S]
        if len(set(S)) > 1: return BC.rot_stat(S)
        if not S[0]: return None
        R = S[0]
def third_A(kp, Qc):
    T, pi = diag(Qc)
    if len(T) >= 2:
        Tc = from_mults(T)          # μ(Tc) ≡ μ(Qc) ≡ 0
        orb = [Tc]
        for _ in range(4): orb.append(sigma1(orb[-1]))
        assert sigma1(orb[-1]) == Tc
        m = min(orb)
        return 'F1', orb.index(Tc) - orb.index(m) if False else (-orb.index(m)) % 5
    ps = pi_stat(pi)
    if ps is not None: return 'F2', ps
    (s, v), = T.items()
    c = charges_of[kp]
    return 'R1', (ALPHA * sum(i * i * c[i] for i in range(5)) + J * sum(i * i * v[i] for i in range(5))) % 5

def tQ(k2, Q):
    Q = [tuple(q) for q in Q]
    if len(set(Q)) > 1: return BC.rot_stat(Q)
    return BC.t_stat(k2, Q[0])

def work(task):
    w, ci = task
    c, k = cores[n - 5 * w][ci]
    cnt = Counter(); cntR = Counter(); kinds = Counter()
    for Q in tuples(w):
        lam = ctk.from_abacus(c, list(Q), 5)
        cell = ctk.garvan25(list(lam))
        if w % 5 == 0:
            cnt[(cell, tQ(gamma[gamma[k]], Q))] += 1
        else:
            kind, t = third_A(gamma[k], canon(Q))
            cnt[(cell, t)] += 1; kinds[kind] += 1
            if kind == 'R1': cntR[(cell, t)] += 1
    return cnt, cntR, kinds

if __name__ == '__main__':
    tasks = [(w, ci) for w in range(0, n // 5 + 1) if n - 5 * w in cores for ci in range(len(cores[n - 5 * w]))]
    tasks.sort(key=lambda t: -t[0])
    cnt = Counter(); cntR = Counter(); kinds = Counter()
    with Pool(int(os.environ.get('NPROC', '6'))) as P:
        for a, b, k in P.imap_unordered(work, tasks, chunksize=1):
            cnt.update(a); cntR.update(b); kinds.update(k)
    tot = sum(cnt.values()); vals = sorted(set(cnt.values()))
    print(f"n={n} α={ALPHA} j={J}: partizioni {tot}; classi (cella, terza): {len(cnt)}, taglie {vals[:6]}; crank mod 125: {len(cnt) == 125 and len(vals) == 1}")
    print(f"tipi su 5∤w: {dict(kinds)}")
    cells = sorted({c for c, _ in cntR})
    okR = all(len({cntR[(c, v)] for v in range(5)}) == 1 for c in cells)
    print(f"R1' per cella: {len(cells)} celle, taglie {sorted(set(cntR.values()))[:6]}, equidistribuita in ogni cella: {okR}")
