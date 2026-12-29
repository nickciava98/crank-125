"""k47: s(kappa) = r0 - sum(r_i^2 - r_i r_{i+1}) = 0 mod 5 per ogni 5-nucleo di taglia = 4 mod 5.
r in coordinate alpha dal Lemma R5 (k47/r_formula.py): polinomio intero, quindi s mod 5 dipende da alpha mod 5;
controllo su tutti i 625 punti di F5^4, più controllo diretto su tutti i nuclei di taglia <= 600 con ctk."""
import itertools
import sys
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk

def r_of(a0, a1, a2, a3):
    P = 3*a0**2 + 2*a0*a1 + 3*a0*a2 + 4*a0*a3 + 2*a1**2 + a1*a2 + 3*a1*a3 + 2*a2**2 + 2*a2*a3 + 3*a3**2
    return [P - 4*a0 - 3*a1 - 3*a2 - 4*a3 + 2, P - 4*a0 - 2*a1 - 2*a2 - 3*a3 + 1, P - 2*a0 - 2*a1 - a2 - 2*a3,
            P - 2*a0 - a1 - 2*a2 - 2*a3, P - 3*a0 - 2*a1 - 2*a2 - 4*a3 + 1]
bad = sum(1 for p in itertools.product(range(5), repeat=4)
          if (lambda r: (r[0] - sum(r[i]**2 - r[i]*r[(i+1) % 5] for i in range(5))) % 5)(r_of(*p)) != 0)
print("punti di F5^4 con s != 0 mod 5:", bad, "su 625")
cnt = bad2 = 0
for size, c in ctk.cores_upto(5, 600):
    if size % 5 != 4: continue
    kap = ctk.from_abacus(list(c), [()] * 5, 5); r = ctk.rvec(kap, 5); cnt += 1
    if ctk.garvan_s(r) % 5: bad2 += 1
print(f"nuclei di taglia = 4 mod 5, <= 600: {cnt}, con s != 0 mod 5: {bad2}")
