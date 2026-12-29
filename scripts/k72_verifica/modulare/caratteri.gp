G=znstar(625,1);
for(a=1,624, if(gcd(a,5)==1, c=znconreyconductor(G,a); if(c==5 || (type(c)=="t_VEC" && c[1]==5), print(a," ",c, " ord ", charorder(G,a), " par ", zncharisodd(G,a)))));
mf=mfinit([625,2],4); print("M2(625) full dim ", mfdim(mf));
