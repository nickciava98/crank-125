"""Riga 7: L_r(z) = Σ_{s≡d, t≡e (2), d+2e≡r (5)} z^{s−t} q^{B+D+E}, valutata in virgola mobile (q reale piccolo).
Per una costante w, controlla se L_r si annulla in z con z² = x^k (x = q⁵), cioè dove (z²x;x)(z⁻²x;x) si annulla,
e dove si annulla (zx;x)(z⁻¹x;x) (z = x^k): test di esistenza di un'identità con z generico."""
import cmath
q=0.3; x=q**5; R=12
def L(r,z):
    tot=0
    for s in range(-R,R+1):
        for t in range(-R,R+1):
            b=1.25*(3*s*s+4*s*t+3*t*t)+2.5*(s+t)
            for d in range(-R,R+1):
                if (d-s)%2: continue
                for e in range(-R,R+1):
                    if (e-t)%2 or (d+2*e-r)%5: continue
                    tot+=z**(s-t)*q**(b+(5*d*d-6*d)/4+(5*e*e-2*e)/4)
    return tot
for r in range(5):
    vals=[]
    for name,z in (('z=1',1.0),('z=-1',-1.0),('z=x^(1/2)',x**0.5),('z=x',x),('z=-x^(1/2)',-x**0.5),('z=x^(1/4)',x**0.25),('z=i',1j)):
        vals.append(f'{name}: {abs(L(r,z)):.3e}')
    print(f'r={r}: '+'  '.join(vals))
