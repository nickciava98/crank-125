import itertools
from sympy import isprime, n_order
def cnt(J,E):
    from collections import Counter
    d=Counter({0:1})
    for _ in range(2*J+1):
        nd=Counter()
        for s,v in d.items():
            for e in range(-E,E+1): nd[s+e]+=v
        d=nd
    return d[1]
print("Pi(3,5)",cnt(3,5),"Pi(3,3)",cnt(3,3),"Pi(2,3)",cnt(2,3),"Pi(1,2)",cnt(1,2))
for P,g,o in [(2147482501,None,125),(2147479751,None,125),(2147482921,870035514,5),(2147482951,1025815503,5),(1073740501,None,125)]:
    print(P,isprime(P),"P-1 mod",o,(P-1)%o, "ord g:", n_order(g,P) if g else '-')
# DFA counts: accessible from 0, labelled, divide by (s-1)!
import math
def acc_count(s):
    tot=0
    for dl in itertools.product(range(s),repeat=2*s):
        seen={0}; st=[0]
        while st:
            q=st.pop()
            for x in (0,1):
                r=dl[2*q+x]
                if r not in seen: seen.add(r); st.append(r)
        if len(seen)==s: tot+=1
    return tot//math.factorial(s-1), tot%math.factorial(s-1)
for s in range(1,5): print("s",s,acc_count(s))
