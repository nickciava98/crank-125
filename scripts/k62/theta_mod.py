"""k62: controllo numerico (non una prova) della modularità di θ_α(τ) = Σ_c ω^{α Σ i² c_i} q^{|κ(c)|+1}:
per γ = [[a,b],[c,d]] ∈ Γ0(625) con d ≡ 1 (mod 5) ci si aspetta θ_α(γτ) = λ(γ)(cτ+d)² θ_α(τ), |λ| = 1, λ indipendente da τ.
Controllo negativo: con d ≢ 1 (mod 5) il rapporto non è costante."""
import cmath, mpmath, sys
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto
mpmath.mp.dps = 30
S = 26000
cores = cores_upto(5, S)
def theta(al, tau):
    w = cmath.exp(2j*cmath.pi/5)
    tot = mpmath.mpc(0)
    for s, c in cores:
        u = sum(i*i*c[i] for i in range(5)) % 5
        tot += mpmath.exp(2j*mpmath.pi*(al*u/mpmath.mpf(5) + tau*(s+1)))
    return tot
def test(al, g, taus):
    a, b, c, d = g
    out = []
    for t in taus:
        gt = (a*t + b)/(c*t + d)
        out.append(theta(al, gt)/((c*t + d)**2*theta(al, t)))
    return out
c = 625
for (a, b, d) in [(1, 0, 1), (521, 5, 6), (2, 1, 313)]:          # d = 1, 6 (≡ 1 mod 5), 313 (≡ 3)
    assert a*d - b*c == 1
    x0 = -d/mpmath.mpf(c)
    taus = [x0 + mpmath.mpf(k)/(c*400) + 1j/mpmath.mpf(c) for k in (-1, 0, 2)]
    r = test(1, (a, b, c, d), taus)
    print(f"γ=[[{a},{b}],[{c},{d}]]:", [mpmath.nstr(z, 8) for z in r], "|λ|:", [mpmath.nstr(abs(z), 6) for z in r])
