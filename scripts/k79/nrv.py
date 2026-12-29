"""Riga 7, prova elementare: le serie N_{r,v}(q) = Σ_{c: |κ|≡r (5), Q(c)≡v} q^{(|κ|-r)/5} dei 5-nuclei.
Stampa, per ogni r, i vettori dei primi coefficienti e prova a scrivere le differenze N_{r,v}-N_{r,0} come prodotti."""
import itertools, sys
from fractions import Fraction
L=int(sys.argv[1]) if len(sys.argv)>1 else 60      # ordine in q delle componenti
M5=5*L+4
R=1
while 2.5*(R-1)**2 <= M5+50: R+=1
N=[[[0]*(L+1) for v in range(5)] for r in range(5)]
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<=M5:
        r=sz%5; N[r][sum(i*i*cc[i] for i in range(5))%5][sz//5]+=1
def eta_exps(f):
    v=next((i for i,x in enumerate(f) if x),None)
    if v is None: return None
    c=f[v]; g=[Fraction(x,c) for x in f[v:]]; Lf=len(g); out=[]
    for n in range(1,Lf):
        e=-g[n]; out.append(e)
        ser=[Fraction(0)]*Lf; ser[0]=Fraction(1); b=Fraction(1); k=1
        while n*k<Lf:
            b=b*(-e-k+1)/k; ser[n*k]=b*(-1)**k; k+=1
        g=[sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(Lf)]
    return v,c,[str(x) for x in out]
for r in range(5):
    for v in range(5): print('r',r,'v',v,N[r][v][:10])
    for v in range(1,5):
        d=[N[r][v][m]-N[r][0][m] for m in range(L+1)]
        print('  diff v',v,eta_exps(d) if any(d) else 'zero')
