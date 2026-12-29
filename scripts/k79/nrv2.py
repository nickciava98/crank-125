"""Riga 7: differenze N_{r,v}-N_{r,w} dei 5-nuclei come prodotti q^a·c·∏(1-q^n)^{e_n} con e_n periodico mod 25.
Stampa la tabella e_n per n mod 25 se periodica fino a L."""
import itertools, sys
from fractions import Fraction
L=int(sys.argv[1]) if len(sys.argv)>1 else 80
M5=5*L+4
R=1
while 2.5*(R-1)**2 <= M5+50: R+=1
N=[[[0]*(L+1) for v in range(5)] for r in range(5)]
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<=M5:
        N[sz%5][sum(i*i*cc[i] for i in range(5))%5][sz//5]+=1
def eta_exps(f):
    v=next((i for i,x in enumerate(f) if x),None)
    c=f[v]; g=[Fraction(x,c) for x in f[v:]]; Lf=len(g); out=[]
    for n in range(1,Lf):
        e=-g[n]; out.append(e)
        ser=[Fraction(0)]*Lf; ser[0]=Fraction(1); b=Fraction(1); k=1
        while n*k<Lf:
            b=b*(-e-k+1)/k; ser[n*k]=b*(-1)**k; k+=1
        g=[sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(Lf)]
    return v,c,out
import json
res={}
for r in range(5):
    for v in range(5):
        for w in range(v+1,5):
            d=[N[r][v][m]-N[r][w][m] for m in range(L+1)]
            if not any(d): print(f'r{r} N{v}-N{w}: 0'); continue
            a,c,e=eta_exps(d)
            per=all(e[n-1]==e[(n-1)%25] for n in range(26,len(e)+1))
            if per and all(x.denominator==1 for x in e[:25]):
                tab=[int(x) for x in e[:25]]
                print(f'r{r} N{v}-N{w}: q^{a}·{c}·∏(1-q^n)^e, e(n mod 25, n=1..25)={tab}')
            else: print(f'r{r} N{v}-N{w}: non prodotto periodico')
