"""k60: funzione generatrice esatta di |B| e |A0| tramite la 5-dissezione di 1/E (Hirschhorn cap. 8).
1/E(q) = (E25^5/E5^6)·D(q, R), D = R^-4 + qR^-3 + 2q^2R^-2 + 3q^3R^-1 + 5q^4 - 3q^5R + 2q^6R^2 - q^7R^3 + q^8R^4,
R = R(q^5). Allora U5(1/E^5) = (E5^25/E1^30)·[parte di D^5 con esponente di q ≡ 0 mod 5](q^5->q), e
Σ|B|q^M = (E5^5/E1)·U5(1/E^5) (|B| = [q^M] C·Σ p5(5j)q^j). Controllo in interi esatti contro la definizione."""
import sympy as sp
q, R = sp.symbols('q R')
D = R**-4 + q*R**-3 + 2*q**2*R**-2 + 3*q**3*R**-1 + 5*q**4 - 3*q**5*R + 2*q**6*R**2 - q**7*R**3 + q**8*R**4
D5 = sp.Poly(sp.expand(D**5 * R**20), q, R)
U = 0
for (a, b), c in D5.terms():
    if a % 5 == 0: U += c * q**(a//5) * R**(b - 20)
U = sp.expand(U)
print("U5(D^5) (q^5->q) =", U)
u = sp.symbols('u')
# tentativo: R^-20 · polinomio in u = q R^5
cand = sp.expand(U * R**20)
print("R^20·U =", sp.factor(cand))
# controllo numerico: serie in q con R(q) = prod (1-q^{5n-1})(1-q^{5n-4})/((1-q^{5n-2})(1-q^{5n-3}))
L = 60
def series_prod(fs, L):
    s = [0]*(L+1); s[0] = 1
    for f in fs:
        t = [0]*(L+1)
        for i, x in enumerate(s):
            if x:
                for j, y in enumerate(f):
                    if i+j > L: break
                    t[i+j] += x*y
        s = t
    return s
def mul(a, b):
    c = [0]*(L+1)
    for i, x in enumerate(a):
        if x:
            for j in range(L+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    b = [0]*(L+1); b[0] = sp.Integer(1)/a[0]
    for n in range(1, L+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))/a[0]
    return [int(x) for x in b]
def eul(s):
    e = [0]*(L+1); e[0] = 1
    for k in range(s, L+1, s):
        for m in range(L, k-1, -1): e[m] -= e[m-k]
    return e
def gp(e, num, den):   # prod (1-q^{5n-e}) ...
    pass
num = [1]+[0]*L; den = [1]+[0]*L
for n in range(1, L+1):
    for e, tgt in ((1, 'n'), (4, 'n'), (2, 'd'), (3, 'd')):
        k = 5*n - e
        if k > L: continue
        f = [0]*(L+1); f[0] = 1; f[k] = -1
        if tgt == 'n': num = mul(num, f)
        else: den = mul(den, f)
Rs = mul(num, inv(den)); Ri = inv(Rs)
def Rpow(k): 
    r = [1]+[0]*L
    for _ in range(abs(k)): r = mul(r, Rs if k > 0 else Ri)
    return r
E1 = eul(1); E5 = eul(5)
UP = [0]*(L+1)
for (a, b), c in sp.Poly(cand, q, R).terms():
    t = [0]*(L+1); 
    rp = Rpow(b - 20)
    for i in range(L+1-a): t[i+a] += int(c)*rp[i]
    UP = [x+y for x, y in zip(UP, t)]
E5_25 = [1]+[0]*L
for _ in range(25): E5_25 = mul(E5_25, E5)
iE1 = inv(E1); iE1_30 = [1]+[0]*L
for _ in range(30): iE1_30 = mul(iE1_30, iE1)
lhs = mul(mul(E5_25, iE1_30), UP)
p = iE1; p5 = [1]+[0]*L
for _ in range(5): p5 = mul(p5, p)
LL = L//5
ok = all(lhs[j] == p5[5*j] for j in range(LL+1))
print("U5(1/E^5) = (E5^25/E1^30)·U:", "OK" if ok else "FALLITO", "fino a q^%d" % LL)
