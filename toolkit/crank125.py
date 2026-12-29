"""Crank modulo 125 (Teorema C125, giro 60) calcolato direttamente su una partizione λ di n ≡ 74, 99, 124 (mod 125):
crank125(λ) = (garvan25(λ), T(λ)) ∈ (Z/5)^3. λ -> (cariche c, quoziente Q) con l'abaco; κ = nucleo, w = |Q|.
5 | w: T = statistica del Teorema B su (γ²(κ), Q); 5 ∤ w: T = t125(γ(κ), Q ruotato a μ ≡ 0).
Forma semplificata (giro 62, default): F1 (orbita libera di σ1), altrimenti il momento secondo Q(c) + Q(m) su R1 (π
qualunque). Con f2=True la forma del giro 60 (F1, F2 con la rotazione del primo quoziente iterato di π, R1').
Uso: python3 crank125.py n [NPROC]  -> controlla l'equidistribuzione sulle partizioni di n enumerate come partizioni."""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'scripts', 'k51'))
import ctk, theta_iter as TI
_cwd = os.getcwd(); os.chdir(os.path.join(HERE, '..', 'scripts'))
import bcrank as BC
os.chdir(_cwd)

class Crank125:
    def __init__(self, n, f2=False):
        self.n = n
        self.f2 = f2
        cores = {}
        for s, c in ctk.cores_upto(5, n):
            k = ctk.from_abacus(list(c), [()] * 5, 5)
            cores.setdefault(s, []).append((list(c), k))
        nv2core = {TI.nvec(k): k for S in cores.values() for _, k in S}
        self.gamma = {}
        for s, L in cores.items():
            if 5 * s + 4 > n: continue
            for _, k in L:
                for th in TI.thetas(TI.nvec(k)): self.gamma[nv2core[th]] = k
        self.charges = {k: c for S in cores.values() for c, k in S}

    @staticmethod
    def _canon(Q):
        for c in range(5):
            R = tuple(Q[(i - c) % 5] for i in range(5))
            if sum(i * sum(q) for i, q in enumerate(R)) % 5 == 0: return R
    @staticmethod
    def _mults(Q):
        return {s: [q.count(s) for q in Q] for s in sorted({x for q in Q for x in q})}
    @staticmethod
    def _from_mults(M):
        return tuple(tuple(sorted([s for s in M for _ in range(M[s][i])], reverse=True)) for i in range(5))
    def _sigma1(self, T):
        M = self._mults(T); s0 = min(M); v = M[s0]
        M[s0] = [v[(i - 1) % 5] for i in range(5)]
        return self._canon(self._from_mults(M))
    def _t125(self, kp, Qc):
        M = self._mults(Qc); T = {}; pi = []
        for s, v in M.items():
            d = min(v); pi += [s] * d
            if any(x - d for x in v): T[s] = [x - d for x in v]
        if len(T) >= 2:
            orb = [self._from_mults(T)]
            for _ in range(4): orb.append(self._sigma1(orb[-1]))
            return (-orb.index(min(orb))) % 5
        R = tuple(sorted(pi, reverse=True))
        while self.f2:
            _, S = ctk.abacus(list(R), 5); S = [tuple(x) for x in S]
            if len(set(S)) > 1: return BC.rot_stat(S)
            if not S[0]: break
            R = S[0]
        (_, v), = T.items(); c = self.charges[kp]
        return (sum(i * i * c[i] for i in range(5)) + sum(i * i * v[i] for i in range(5))) % 5

    def __call__(self, lam):
        lam = list(lam)
        c, Q = ctk.abacus(lam, 5)
        Q = tuple(tuple(q) for q in Q)
        kap = ctk.core(lam, 5)
        w = sum(map(sum, Q))
        cell = ctk.garvan25(lam)
        if w % 5 == 0:
            k2 = self.gamma[self.gamma[kap]]
            if len(set(Q)) > 1:
                t = BC.rot_stat(list(Q))
            else:
                t = BC.t_stat(k2, Q[0]) if self.f2 else BC.fpair(k2, ctk.core(list(Q[0]), 5))
        else:
            t = self._t125(self.gamma[kap], self._canon(Q))
        return cell, t

def _chunk(args):
    n, first = args
    C = Crank125(n); cnt = Counter()
    for lam in ctk.parts(n - first, first):
        cnt[C([first] + list(lam))] += 1
    return cnt

if __name__ == '__main__':
    from multiprocessing import Pool
    n = int(sys.argv[1]); P = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    cnt = Counter()
    with Pool(P) as pool:
        for c in pool.imap_unordered(_chunk, [(n, f) for f in range(n, 0, -1)]): cnt.update(c)
    vals = sorted(set(cnt.values()))
    print(f"n={n}: partizioni {sum(cnt.values())}, classi {len(cnt)}, taglie {vals[:5]}, crank mod 125: {len(cnt) == 125 and len(vals) == 1}")
