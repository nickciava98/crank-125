"""Riga 7: con D̃_r = q^{r+1}E(x⁵)³G^{1−r}H^{r−2}F(ζ,x) (x = q⁵, ζ = ω^α) controlla
 (P) Π(1,i) = ε_r(ζ − ζ⁻¹)·D̃_r, ε = (+1, −1, −1) per r = 1, 2, 3; Π(1,i) = 0 per r = 0, 4;
 (S) S_r = Π(0,1)+Π(0,i)+Π(1,1) = s_r·D̃_r, s = (2, ζ+ζ⁻¹, 2+ζ+ζ⁻¹, −(2+ζ+ζ⁻¹)) per r = 0..3, S_4 = 0.
(P) è dimostrata dal prodotto triplo (README); (S) equivale al Lemma A."""
import cmath, sys
sys.argv=[sys.argv[0]]+sys.argv[1:]
exec(open('four3.py').read().split('for alpha in (1,2):')[0])
ok=True
for alpha in (1,2,3,4):
    z=cmath.exp(2j*cmath.pi*alpha/5)
    for r in range(5):
        P={}
        for p in (0,1):
            for lam in (1,1j):
                P[(p,lam)]=mul(mul(T(p,lam,2,1),T(p,lam*z,None,5)),mul(T(p,lam,(3-2*r)%5,1),T(p,lam,r,1)))
        S=[a+b+c for a,b,c in zip(P[(0,1)],P[(0,1j)],P[(1,1)])]
        if r==4:
            e1=max(abs(x) for x in P[(1,1j)]); e2=max(abs(x) for x in S)
        else:
            c=[1,z**-1,1+z,-(1+z**-1)][r]
            Dt=[v/c for v in RHS(alpha,r)]
            pc=[0,1,-1,-1][r]*(z-1/z); sc=[2,z+1/z,2+z+1/z,-(2+z+1/z)][r]
            e1=max(abs(a-pc*b) for a,b in zip(P[(1,1j)],Dt)); e2=max(abs(a-sc*b) for a,b in zip(S,Dt))
        ok&=e1<1e-7 and e2<1e-7
        print(f'α={alpha} r={r}: errore (P) {e1:.1e}, errore (S) {e2:.1e}')
print('TUTTO OK' if ok else 'DIFFERENZE')
