\\ Secondo modo (indipendente da classi.c): p(n) esatto con numbpart (Hardy-Ramanujan-Rademacher), F(n+1) con fibonacci.
\\ Per ogni classe r mod L cerca il primo n = r + jL con m non| c(n); stampa le classi senza testimone fino a N.
chk(m, L, N) = {
  my(nowit = List(), maxw = 0, t0 = getabstime());
  for (r = 0, L - 1,
    my(found = 0);
    forstep (n = r, N, L,
      if ((fibonacci(n + 1) - numbpart(n)) % m, found = 1; maxw = max(maxw, n); break));
    if (!found, listput(nowit, r)));
  printf("m=%d L=%d N=%d: classi senza testimone (m|c su tutta la classe fino a N): %d %s; testimone max %d; %d ms\n",
         m, L, N, #nowit, if (#nowit <= 12, Vec(nowit), ""), maxw, getabstime() - t0);
}
chk(5, 25, 3000); chk(25, 125, 5000); chk(125, 625, 20000); chk(7, 392, 20000); chk(11, 1210, 20000);
chk(49, 392, 20000); chk(121, 13310, 140000); chk(625, 15625, 200000); chk(343, 19208, 200000);
chk(1331, 146410, 1500000);
quit
