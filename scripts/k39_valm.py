import sys
sys.path.insert(0,"../toolkit")
from ctk import parts, quotient_sizes
# penum-style m (come in k39.c)
def m_pen(lam):
    l=len(lam); B=5*((l+4)//5) or 5; cnt5=[0]*5; q=[0]*5
    for i in range(B,0,-1):
        li=lam[i-1] if i<=l else 0; beta=li-i+B; r=beta%5; lev=beta//5
        q[r]+=lev-cnt5[r]; cnt5[r]+=1
    return [q[k]%5 for k in range(5)]
for n in (24,49):
    exact_match=0; mset_match=0; tot=0
    for lam in parts(n):
        a=m_pen(lam); b=[x%5 for x in quotient_sizes(lam,5)]
        if a==b: exact_match+=1
        if sorted(a)==sorted(b): mset_match+=1
        tot+=1
    print(f"n={n}: m_pen==ctk.quotient_sizes (mod5) esatto {exact_match}/{tot}, come multiset {mset_match}/{tot}")
