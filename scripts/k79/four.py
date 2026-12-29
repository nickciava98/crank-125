"""Riga 7, Lemma A ridotto a quattro prodotti. Afferma (dimostrato in README, qui controllato):
  Σ_{5-nuclei, |κ|≡r} ω^{αQ(c)} q^{|κ|+1} = Σ_{(U,v,A,B)∈L_r} ω^{αv} q^{(U²+5v²+A²+B²)/8}
     = ½[Π(0,1) + Π(0,i) + Π(1,1) − Π(1,i)],
  Π(p,λ) = T(p,λ;2,5,1)·T(p,λω^α;*,*,5)·T(p,λ;3−2r,5,1)·T(p,λ;r,5,1),
  T(p,μ;a,5,c) = Σ_{x≡p (2), x≡a (5)} μ^x q^{c x²/8} (a = * : nessuna condizione mod 5).
Inoltre: la mappa c ↦ (U,v,A,B) è una biiezione ℤ⁴ → L = ⊔_r L_r (determinante ±400 = indice di L)."""
import itertools, cmath, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 60
M=8*(N+1)
import numpy as np
Mx=np.array([[5,5,5,5],[1,-1,-1,1],[3,1,-1,-3],[1,-3,3,-1]])
print('det della parte lineare:',round(np.linalg.det(Mx)))
ok=True
for alpha in (0,1,2):
    w=cmath.exp(2j*cmath.pi*alpha/5)
    for r in range(5):
        direct=[0j]*(M+1)
        R=1
        while 5*(R-1)**2/4<=N+20: R+=1
        for c in itertools.product(range(-R,R+1),repeat=4):
            cc=(-sum(c),)+c
            k=sum(5*x*x for x in cc)//2+sum(i*x for i,x in enumerate(cc))
            if k>N or sum(i*x for i,x in enumerate(cc))%5!=r: continue
            direct[8*(k+1)]+=w**(sum(i*i*x for i,x in enumerate(cc))%5)
        def T(p,mu,a,coef):
            s=[0j]*(M+1); X=int((M/coef)**0.5)+3
            for x in range(-X,X+1):
                if (x-p)%2 or (a is not None and (x-a)%5): continue
                e=coef*x*x
                if e<=M: s[e]+=mu**x
            return s
        def mul(a,b):
            out=[0j]*(M+1)
            ia=[i for i,v in enumerate(a) if abs(v)>1e-12]; ib=[i for i,v in enumerate(b) if abs(v)>1e-12]
            for i in ia:
                for j in ib:
                    if i+j<=M: out[i+j]+=a[i]*b[j]
            return out
        tot=[0j]*(M+1)
        for p in (0,1):
            for lam,sg in ((1,1),(1j,1 if p==0 else -1)):
                P=mul(mul(T(p,lam,2,1),T(p,lam*w,None,5)),mul(T(p,lam,(3-2*r)%5,1),T(p,lam,r,1)))
                tot=[t+0.5*sg*x for t,x in zip(tot,P)]
        err=max(abs(a-b) for a,b in zip(direct,tot))
        ok&=err<1e-6
        print(f'α={alpha} r={r}: max |diretta − ½ΣΠ| = {err:.1e}')
print('TUTTO OK' if ok else 'DIFFERENZE')
