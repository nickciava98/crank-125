"""Inverse esplicite delle mappe theta_i di GKS 1990 (5.3) sulle coordinate c1..c4 (c0 = -somma), per Pi/Theta5.lean.
theta_i(m) = A_i m + b_i; A_i^{-1} ha denominatore 5: stampa 5*A_i^{-1} e la traslazione."""
from fractions import Fraction as F
import sympy as sp
m1,m2,m3,m4=sp.symbols('m1 m2 m3 m4')
T={0:[m1+2*m2+2*m4+1,-m1-m2+m3+m4+1,2*m1+m2+2*m3,-2*m2-2*m3-m4-1,-2*m1-m3-2*m4-1],
1:[2*m1+m3+2*m4+1,-m2-2*m3-2*m4-1,-2*m1-2*m2-m4,m1+2*m2+2*m3,-m1+m2-m3+m4],
2:[m1-m2+m3-m4,2*m2+2*m3+m4+1,-m1-2*m3-2*m4-1,-2*m1-2*m2-m3,2*m1+m2+2*m4],
3:[-2*m1-m2-2*m4,-m1-2*m2-2*m3,2*m2+m3+2*m4+1,m1+m2-m3-m4-1,2*m1+2*m3+m4],
4:[-2*m1-2*m3-m4,2*m1+2*m2+m3,m1-m2-m3+m4,m2+2*m3+2*m4+1,-m1-2*m2-2*m4-1]}
n1,n2,n3,n4=sp.symbols('n1 n2 n3 n4')
for i in range(5):
    assert sp.expand(sum(T[i]))==0
    sol=sp.solve([sp.Eq(T[i][k],v) for k,v in zip(range(1,5),[n1,n2,n3,n4])],[m1,m2,m3,m4],dict=True)[0]
    print(i,[sp.expand(5*sol[x]) for x in (m1,m2,m3,m4)])
