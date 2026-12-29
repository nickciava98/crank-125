import sys; sys.path.insert(0,'/tmp/rf125')
from math import lcm
exec(open('/tmp/rf125/c1.py').read().split('N=12000')[0])
N=30000
MOD=5**4*7**3*11**2
p=pmod(N,MOD); F=fib(N+2,MOD)
def z(T):
    a,b,i=0,1,0
    while True:
        a,b=b,(a+b)%T; i+=1
        if a==0: return i
for T in (5,25,125,7,11,625,49,343,121):
    L=lcm(z(T),T)
    good=[r for r in range(L) if all(p[n]%T==0 and (F[n+1]-p[n])%T==0 for n in range(r,N+1,L))]
    print(T,"z=",z(T),"L=",L,"progressioni (r mod L):",good, "kmax", (N)//L)
