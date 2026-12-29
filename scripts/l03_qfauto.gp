\\ Teorema O, passo 1: gruppi di automorfismi (Plesken-Souvignier, qfauto) dei reticoli
\\ M_k = {(x_1..x_k) in L^k : sum b.x_i = 0 mod 5}, L = {x in Z^5 : sum x = 0}, b = (0,1,2,3,4);
\\ M_2^3, M_1^6 e M25 = {n in Z^25 : sum n = 0, sum i n_i = 0 mod 25}.
default(parisizemax, 2000000000);
mk(k, p) = {
  my(B = matrix(p*k, (p-1)*k), f = vector((p-1)*k), K, S);
  for (b = 0, k-1, for (i = 1, p-1, B[p*b+i, (p-1)*b+i] = 1; B[p*b+i+1, (p-1)*b+i] = -1));
  for (c = 1, (p-1)*k, f[c] = sum(r = 1, p*k, ((r-1) % p) * B[r, c]));
  K = matkermod(Mat(f), p);
  S = mathnf(concat(K, p*matid((p-1)*k)));
  [(B*S)~ * (B*S), B*S];
}
blockdiag(G, m) = { my(n = #G, H = matrix(n*m, n*m)); for (t = 0, m-1, for (i = 1, n, for (j = 1, n, H[t*n+i, t*n+j] = G[i, j]))); H; }
for (k = 1, 6, my(G = mk(k, 5)[1], t = getabstime(), A = qfauto(G)); printf("M_%d rango %d det %d |Aut| = %d  (4*k!*10^k = %d)  %d ms\n", k, #G, matdet(G), A[1], 4*k!*10^k, getabstime() - t));
G2 = mk(2, 5)[1]; A = qfauto(blockdiag(G2, 3)); printf("M_2^3: |Aut| = %d, 28800^3*6 = %d\n", A[1], 28800^3*6);
G1 = mk(1, 5)[1]; A = qfauto(blockdiag(G1, 6)); printf("M_1^6: |Aut| = %d, 240^6*720 = %d\n", A[1], 240^6*720);
\\ M25
{
  my(B = matrix(25, 24), f = vector(24), K, S, G, A);
  for (i = 1, 24, B[i, i] = 1; B[i+1, i] = -1);
  for (c = 1, 24, f[c] = sum(r = 1, 25, (r-1) * B[r, c]));
  K = matkermod(Mat(f), 25);
  S = mathnf(concat(K, 25*matid(24)));
  G = (B*S)~ * (B*S);
  A = qfauto(G);
  printf("M25 rango %d det %d |Aut| = %d (|{+-1} x AGL(1,Z/25)| = %d)\n", #G, matdet(G), A[1], 2*25*20);
}
quit;
