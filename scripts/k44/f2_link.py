# Independent check: D25 (my fixed-n character decomposition) equals [q^n] of the F2 generating function
# at level 25.  F2 (preprint) factorizes the 54-coord GF as C_a(x) * prod_r C_{a_r}(z^{b_r} x^5) *
# prod_{r,s} P(z^{5 b_r + b_rs} x^{25}), z = zeta_25.  Extracting [x^n] must give sum_lambda z^{s_theta}
# for the depth-2 statistic with A0=a, Ar=a_r, b=b, B=b_rs.  This confirms D25 = [q^n] F2 (so D25 is a
# corollary of F2, honestly), and that the NEW content is the level-125 rung (D125) + t-general.
import sys, random
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/scripts/k44"))
import decomp_tower as DT
from decomp_tower import Cyc, fivecores, G25, W25

def Cseries(a, bz, scale, N, maxdeg):
    # C_a at level N with charge-coeff a (length5), extra per-size coeff bz, variable x^scale:
    # sum over 5-cores kappa of x^{scale*|kappa|} * zeta^{a.c(kappa) + bz*|kappa|}
    out=[Cyc(N) for _ in range(maxdeg+1)]
    for c,sz in fivecores(maxdeg):
        d=scale*sz
        if d<=maxdeg:
            e=sum(a[i]*c[i] for i in range(5))+bz*sz
            out[d]=out[d].add(Cyc.mono(N,e))
    return out

def pseries(coef, scale, N, maxdeg):
    # P(zeta^coef x^scale) = sum_m p(m) x^{scale m} zeta^{coef m}
    p=DT.pcount(maxdeg)
    out=[Cyc(N) for _ in range(maxdeg+1)]
    for m in range(maxdeg//scale+1):
        out[scale*m]=Cyc.mono(N,coef*m,p[m])
    return out

def conv(f,g,maxdeg):
    out=[Cyc(f[0].t if hasattr(f[0],'t') else 25) for _ in range(maxdeg+1)]
    N=f[0].N
    for i in range(maxdeg+1):
        if all(x==0 for x in f[i].v): continue
        for j in range(maxdeg+1-i):
            if all(x==0 for x in g[j].v): continue
            out[i+j]=out[i+j].add(f[i].mul(g[j]))
    return out

def f2_coeff(n,A0,Ar,b,Brs,N=25):
    md=n
    acc=Cseries(A0,0,1,N,md)                      # C_a(x)
    for r in range(5):
        acc=conv(acc, Cseries(Ar[r], b[r], 5, N, md), md)   # C_{a_r}(z^{b_r} x^5)
    for r in range(5):
        for s in range(5):
            coef=5*b[r]+Brs[5*r+s]
            acc=conv(acc, pseries(coef, 25, N, md), md)      # P(z^{5b_r+b_rs} x^25)
    return acc[n]

if __name__=="__main__":
    rng=random.Random(3)
    cores5=fivecores(124)
    allok=True
    for n in [49,74,99]:
        for tr in range(3):
            A0=[rng.randrange(25) for _ in range(5)]
            Ar=[[rng.randrange(25) for _ in range(5)] for _ in range(5)]
            b=[rng.randrange(25) for _ in range(5)]
            Brs=[rng.randrange(25) for _ in range(25)]
            # D25 side:
            J=n//25; d25=Cyc(25)
            for j in range(J+1):
                m=n-25*j
                if m>=0: d25=d25.add(G25(m,25,A0,Ar,b,cores5).mul(W25(j,25,Brs,b)))
            # F2 side:
            f2=f2_coeff(n,A0,Ar,b,Brs)
            ok=d25.eq(f2); allok&=ok
            print(f"n={n} tr={tr}: D25 == [q^n]F2 : {'OK' if ok else 'MISMATCH'}")
    print("LINK:", "ALL OK" if allok else "FAIL")
