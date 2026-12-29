\\ Riga 16 (d), secondo modo: i fattori del passo modulare di C125 stanno negli spazi dichiarati?
\\ Test: il vettore dei coefficienti q^0..q^L si scrive come combinazione razionale di una base Q dello spazio
\\ (parti reale e immaginaria delle basi con carattere), con L oltre il limite di Sturm dello spazio.
default(parisize, 2*10^9);
read("coef900.gp");
L = 900;
realbasis(mf, L) = {
  my(B = mfbasis(mf), V = List());
  for (i = 1, #B, my(c = mfcoefs(B[i], L));
    my(re = vector(L+1, j, my(x = lift(c[j])); if (type(x) == "t_POL", polcoef(x, 0, variable(x)), x)));
    my(im = vector(L+1, j, my(x = lift(c[j])); if (type(x) == "t_POL", polcoef(x, 1, variable(x)), 0)));
    listput(V, re); if (im != vector(L+1), listput(V, im)));
  matrix(L+1, #V, j, i, V[i][j]) };
cond5(G,a) = my(c = znconreyconductor(G,a)); if (type(c) == "t_VEC", c[1] == 5, c == 5);
inspace(M, v) = { my(x = matinverseimage(M, v~)); if (#x == 0, 0, M*x == v~) };
\\ peso 2, livello 625, caratteri banale e (./5): G(625) con carattere banale
m1 = mfinit([625,2],4); m2 = mfinit([625,2,Mod(624,625)],4);
print("dim M2(625,1) = ", mfdim(m1), ", dim M2(625,(./5)) = ", mfdim(m2));
W2 = matconcat([realbasis(m1, L), realbasis(m2, L)]);
print("rango base peso 2: ", matrank(W2));
for (u = 0, 4, print("qA", u, " in M2(G(625)): ", inspace(W2, eval(Str("qA", u)))));
\\ controllo negativo: una serie non modulare (qA0 con un coefficiente alterato oltre il limite di Sturm 250)
bad = qA0; bad[701] += 1; print("controllo negativo (qA0 alterato a q^700): ", inspace(W2, bad));
\\ eta-quoziente
m5 = mfinit([5,2,Mod(4,5)],4); print("qC in M2(Gamma0(5),(./5)): ", inspace(realbasis(m5, L), qC));
\\ peso 1, livello 25, caratteri dispari di conduttore 5
G25 = znstar(25,1); ch = [a | a <- [1..24], gcd(a,5)==1 && cond5(G25,a) && zncharisodd(G25,a)];
print("caratteri dispari di conduttore 5 mod 25: ", ch);
W1 = realbasis(mfinit([25,1,Mod(ch[1],25)],4), L);
print("dim reale peso 1: ", matrank(W1));
print("Bre in M1(Gamma0(25) cap Gamma1(5)): ", inspace(W1, Bre), "   Bim: ", inspace(W1, Bim));
