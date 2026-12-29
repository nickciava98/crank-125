/* Lifts of several lines in one read of the dump, using the two linear relations mod 5 among the 15 statistics.
   For a = L + (M/5) b:  T(b) = sum_lambda g^{(125/M)(L.S mod M) + 25 b.S}  in F_P,  g of order 125.
   T(b + t Lbar + u) = (unit) * T(b) for u in the relation space R (u.S constant mod 5), so b runs over the 12
   coordinates left after zeroing three pivots p1, p2, p3 (the span of Lbar, u1, u2 is complementary to them).
   One table of 5^12 entries per line; T(b) = 0 are candidates (false zeros in F_P), confirmed by p15check.
   jobs file: one line per job "L0,..,L14 p1 p2 p3 outfile".
   usage: p15lr dump.bin M jobs.txt                                                                          */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define NS 15
#define D 12
#define PC 1073740501ULL
#define G125 884713899ULL
#define BLK (1 << 22)
#define KMAX 16
static uint64_t pw(uint64_t b, uint64_t e){ uint64_t r = 1; b %= PC; while (e){ if (e & 1) r = r*b % PC; b = b*b % PC; e >>= 1; } return r; }
int main(int argc, char **argv){
  if (argc < 4){ fprintf(stderr, "usage\n"); return 1; }
  FILE *fd = fopen(argv[1], "rb"); int M = atoi(argv[2]);
  int L[KMAX][NS], dd[KMAX][D], K = 0; char outn[KMAX][256];
  { FILE *f = fopen(argv[3], "r"); char ls[512];
    while (K < KMAX && fscanf(f, "%511s", ls) == 1){
      int p[3]; char *t = ls; for (int k = 0; k < NS; k++){ L[K][k] = (int)strtol(t, &t, 10); if (*t == ',') t++; }
      if (fscanf(f, "%d %d %d %255s", &p[0], &p[1], &p[2], outn[K]) != 4) return 1;
      int nd = 0; for (int k = 0; k < NS; k++) if (k != p[0] && k != p[1] && k != p[2]) dd[K][nd++] = k;
      K++; }
    fclose(f); }
  uint64_t gp[125], g5p[5]; gp[0] = 1; for (int i = 1; i < 125; i++) gp[i] = gp[i-1]*G125 % PC;
  if (gp[124]*G125 % PC != 1 || gp[25] == 1){ fprintf(stderr, "g has not order 125\n"); return 1; }
  for (int i = 0; i < 5; i++) g5p[i] = gp[25*i];
  uint64_t inv2 = pw(2, PC - 2), g = gp[25], gi = gp[100], g2 = gp[50], g2i = gp[75];
  uint64_t WA = (g + gi) % PC * inv2 % PC, WB = (g2 + g2i) % PC * inv2 % PC;
  uint64_t WC = (g + PC - gi) % PC * inv2 % PC, WD = (g2 + PC - g2i) % PC * inv2 % PC;
  long N = 1; for (int k = 0; k < D; k++) N *= 5;
  uint32_t *H[KMAX]; for (int t = 0; t < K; t++){ H[t] = calloc(N, sizeof(uint32_t)); if (!H[t]){ fprintf(stderr, "oom\n"); return 1; } }
  uint8_t *buf = malloc((size_t)BLK * NS); long np = 0; size_t got;
  while ((got = fread(buf, NS, BLK, fd)) > 0){
    for (size_t i = 0; i < got; i++){
      const uint8_t *s = buf + NS*i; uint8_t s5[NS];
      for (int k = 0; k < NS; k++) s5[k] = s[k] % 5;
      for (int t = 0; t < K; t++){
        long e = 0, x = 0; const int *l = L[t], *q = dd[t];
        for (int k = 0; k < NS; k++) e += (long)l[k]*s[k];
        e = (125/M) * (e % M);
        for (int k = D-1; k >= 0; k--) x = x*5 + s5[q[k]];
        uint32_t v = H[t][x] + (uint32_t)gp[e]; if (v >= PC) v -= PC; H[t][x] = v;
      }
    }
    np += got;
  }
  for (int t = 0; t < K; t++){
    uint32_t *h = H[t]; long stp = 1;
    for (int ax = 0; ax < D; ax++, stp *= 5)
      for (long hi = 0; hi < N; hi += 5*stp) for (long lo = 0; lo < stp; lo++){
        long b = hi + lo; uint64_t v0 = h[b], v1 = h[b+stp], v2 = h[b+2*stp], v3 = h[b+3*stp], v4 = h[b+4*stp];
        uint64_t s1 = v1 + v4, s2 = v2 + v3, d1 = v1 + PC - v4, d2 = v2 + PC - v3;
        uint64_t T1 = (v0 + s1*WA + s2*WB) % PC, T2 = (v0 + s1*WB + s2*WA) % PC;
        uint64_t U1 = (d1*WC + d2*WD) % PC, U2 = (d1*WD + d2*(PC - WC)) % PC;
        h[b] = (uint32_t)((v0 + s1 + s2) % PC);
        h[b+stp] = (uint32_t)((T1 + U1) % PC); h[b+4*stp] = (uint32_t)((T1 + PC - U1) % PC);
        h[b+2*stp] = (uint32_t)((T2 + U2) % PC); h[b+3*stp] = (uint32_t)((T2 + PC - U2) % PC);
      }
    FILE *fz = fopen(outn[t], "w"); long z = 0;
    for (long i = 0; i < N; i++) if (h[i] == 0){
      int bb[NS] = {0}; long q = i; for (int k = 0; k < D; k++){ bb[dd[t][k]] = q % 5; q /= 5; }
      z++; for (int k = 0; k < NS; k++) fprintf(fz, "%s%d", k ? "," : "", (L[t][k] + (M/5)*bb[k]) % M);
      fprintf(fz, "\n");
    }
    fclose(fz);
    printf("M=%d line %d: %ld partitions, zeros %ld -> %s\n", M, t, np, z, outn[t]); fflush(stdout);
    free(h);
  }
  return 0;
}
