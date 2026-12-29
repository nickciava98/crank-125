"""F2 esercitata (obiezione RN-001 di adversarial review): a n = 199 la seconda parte libera di A0 non e' vuota, ma p(199) non si
enumera. Si costruiscono a caso partizioni lambda di n con 5 ∤ w che cadono in F2 (una sola taglia con molteplicita' non
diagonali, parte diagonale pi con un quoziente iterato non costante), si applica la rotazione del primo quoziente
iterato non costante di pi e si controlla, sulla partizione ricostruita, con crank125 del toolkit:
  - lambda' e' una partizione di n, diversa, con lo stesso nucleo; l'orbita ha 5 elementi;
  - garvan25(lambda') = garvan25(lambda);
  - T(lambda') - T(lambda) e' la stessa costante non nulla per tutti i campioni (la statistica e' quella del ramo F2).
Uso: python3 f2_sample.py n campioni seme"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'toolkit'))
import ctk
from crank125 import Crank125

def rand_part(m, rng, maxlen=6):
    out = []
    while m > 0:
        p = rng.randint(1, m); out.append(p); m -= p
        if len(out) >= maxlen and m > 0: out.append(m); break
    return tuple(sorted(out, reverse=True))

def rotate_tower(R):
    """Ruota il primo quoziente iterato non costante di R e ricostruisce R (stessa taglia)."""
    c, S = ctk.abacus(list(R), 5); S = [tuple(x) for x in S]
    if len(set(S)) > 1:
        S2 = [S[(i - 1) % 5] for i in range(5)]
        return tuple(ctk.from_abacus(list(c), [list(x) for x in S2], 5))
    if not S[0]: return None
    R2 = rotate_tower(S[0])
    if R2 is None: return None
    return tuple(ctk.from_abacus(list(c), [list(R2)] * 5, 5))

def main():
    n = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = random.Random(seed); C = Crank125(n)
    cores = [(s, k) for s, L in ((s, [k for _, k in [(None, ctk.from_abacus(list(c), [()] * 5, 5))]])
                                  for s, c in ctk.cores_upto(5, n)) for k in L]
    shifts = {}; done = tries = 0; bad = []
    while done < N and tries < 200 * N:
        tries += 1
        s, kap = rng.choice(cores)
        if (n - s) % 5: continue
        w = (n - s) // 5
        if w % 5 == 0 or w < 6: continue
        # w = 5|pi| + size * sum(v), 5 ∤ size*sum(v)
        size = rng.randint(1, 4)
        sv = rng.randint(1, (w - 5) // size) if (w - 5) // size >= 1 else 0
        if sv == 0 or (size * sv) % 5 == 0 or (w - size * sv) % 5: continue
        pis = (w - size * sv) // 5
        if pis < 1: continue
        pi = rand_part(pis, rng)
        if rotate_tower(pi) is None or rotate_tower(pi) == pi: continue
        v = [0] * 5; rest = sv
        for _ in range(rest):
            v[rng.randrange(5)] += 1
        if min(v) != 0 or len(set(v)) == 1: continue
        Q = [tuple(sorted(list(pi) + [size] * v[i], reverse=True)) for i in range(5)]
        c = ctk.abacus(list(kap), 5)[0]
        lam = tuple(ctk.from_abacus(list(c), [list(q) for q in Q], 5))
        if sum(lam) != n: bad.append(('taglia', lam)); continue
        orbit = [lam]; cur_pi = pi
        for _ in range(4):
            cur_pi = rotate_tower(cur_pi)
            Q2 = [tuple(sorted(list(cur_pi) + [size] * v[i], reverse=True)) for i in range(5)]
            orbit.append(tuple(ctk.from_abacus(list(c), [list(q) for q in Q2], 5)))
        if rotate_tower(cur_pi) != pi: bad.append(('ordine', lam)); continue
        if len(set(orbit)) != 5: bad.append(('orbita', lam)); continue
        try:
            vals = [C(x) for x in orbit]
        except KeyError:
            bad.append(('gamma', lam)); continue
        if any(sum(x) != n or ctk.core(list(x), 5) != kap for x in orbit): bad.append(('nucleo', lam)); continue
        if len({cell for cell, _ in vals}) != 1: bad.append(('cella', lam)); continue
        d = {(vals[i + 1][1] - vals[i][1]) % 5 for i in range(4)}
        if len(d) != 1 or 0 in d: bad.append(('statistica', lam, vals)); continue
        k = d.pop(); shifts[k] = shifts.get(k, 0) + 1
        done += 1
    print(f"n={n}: orbite F2 controllate {done} (tentativi {tries}), anomalie {len(bad)}, salti T(σλ) − T(λ): {shifts}")
    for b in bad[:5]: print('  ', b[:2])

if __name__ == '__main__':
    main()
