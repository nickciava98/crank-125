\\ Riga 16 (d), secondo modo: G_{u,e} = U5(qA^(u)·B_e)·qC e la proiezione P_{u,e} stanno in M5(G(625))?
\\ M5(G(625)) = M5(625,chi) + M5(625,chibar), chi quartico dispari di conduttore 5 (Conrey 182, 443 mod 625).
default(parisize, 4*10^9);
read("coef900.gp"); L = 900;
cond5(G,a) = my(c = znconreyconductor(G,a)); if (type(c) == "t_VEC", c[1] == 5, c == 5);
realbasis(mf, L) = {
  my(B = mfbasis(mf), V = List());
  for (i = 1, #B, my(c = mfcoefs(B[i], L));
    my(re = vector(L+1, j, my(x = lift(c[j])); if (type(x) == "t_POL", polcoef(x, 0, variable(x)), x)));
    my(im = vector(L+1, j, my(x = lift(c[j])); if (type(x) == "t_POL", polcoef(x, 1, variable(x)), 0)));
    listput(V, re); if (im != vector(L+1), listput(V, im)));
  matrix(L+1, #V, j, i, V[i][j]) };
inspace(M, v) = { my(x = matinverseimage(M, v~)); if (#x == 0, 0, M*x == v~) };
mf = mfinit([625,5,Mod(182,625)],4); print("dim M5(625,chi) = ", mfdim(mf), "  polinomio del campo: ", mf.mod);
W5 = realbasis(mf, L); print("rango reale: ", matrank(W5), " (Sturm per G(625), peso 5: 625; coefficienti usati: 0..", L, ")");
{for (u = 0, 4, for (e = 0, 1,
  print("G", u, e, ": ", inspace(W5, eval(Str("G", u, e))), "   P", u, e, ": ", inspace(W5, eval(Str("P", u, e))))))}
bad = G11; bad[801] += 1; print("controllo negativo (G11 alterato a q^800): ", inspace(W5, bad));
\\ controllo: le P_{u,e} con i pesi della prova (alpha, j) danno zero? (la combinazione e' in Z[omega])
