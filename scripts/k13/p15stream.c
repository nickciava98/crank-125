/* Same test as p15lift, streaming the dump (for n = 124, where per-partition arrays do not fit in memory) and
   filling up to K tables per read of the dump.
       T(b) = sum_lambda g^{(125/M)(L.S mod M) + 25 b.S}  in F_P,  g of order 125.
   Three chunk coordinates j0, j1, j2 take the values listed in chunks.txt (one "x,y,z" per line), the other 12
   coordinates are covered by a 12-dimensional DFT of size 5.  T(b) != 0 proves a = L + (M/5) b not equidistributed
   mod M.  Zeros are printed as full vectors a mod M (candidates, to be confirmed by p15check).
   Level 5: M = 5, L = 0, chunks = the 31 projective representatives of F_5^3 and 0,0,0.
   Level M > 5: L a survivor, chunks = (0, x, y) with Lbar[j0] != 0 (b and b + t Lbar are Galois-equivalent).
   usage: p15stream dump.bin M L0,..,L14 j0 j1 j2 chunks.txt K zeros.txt                                        */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define NS 15
#define D 12
#define PC 1073740501ULL
#define G125 884713899ULL
#define BLK (1 << 22)
int main(int argc, char **argv){
  if (argc < 10){ fprintf(stderr, "usage\n"); return 1; }
  FILE *fd = fopen(argv[1], "rb"); int M = atoi(argv[2]);
  int L[NS]; { char *t = argv[3]; for (int k = 0; k < NS; k++){ L[k] = (int)strtol(t, &t, 10); if (*t == ',') t++; } }
  int j0 = atoi(argv[4]), j1 = atoi(argv[5]), j2 = atoi(argv[6]);
  int C[200][3], nc = 0; { FILE *f = fopen(argv[7], "r"); while (nc < 200 && fscanf(f, "%d,%d,%d", &C[nc][0], &C[nc][1], &C[nc][2]) == 3) nc++; fclose(f); }
  int K = atoi(argv[8]);
  int dd[D], nd = 0; for (int k = 0; k < NS; k++) if (k != j0 && k != j1 && k != j2) dd[nd++] = k;
  uint64_t gp[125], g5p[5]; gp[0] = 1; for (int i = 1; i < 125; i++) gp[i] = gp[i-1]*G125 % PC;
  if (gp[124]*G125 % PC != 1 || gp[25] == 1){ fprintf(stderr, "g has not order 125\n"); return 1; }
  for (int i = 0; i < 5; i++) g5p[i] = gp[25*i];
  long N = 1; for (int k = 0; k < D; k++) N *= 5;
  uint32_t **H = malloc(K * sizeof(uint32_t *)); for (int t = 0; t < K; t++) H[t] = malloc(N * sizeof(uint32_t));
  uint8_t *buf = malloc((size_t)BLK * NS);
  FILE *fz = fopen(argv[9], "w"); long ztot = 0, np = 0;
  for (int c0 = 0; c0 < nc; c0 += K){
    int kk = (nc - c0 < K) ? nc - c0 : K;
    for (int t = 0; t < kk; t++) for (long i = 0; i < N; i++) H[t][i] = 0;
    rewind(fd); np = 0; size_t got;
    while ((got = fread(buf, NS, BLK, fd)) > 0){
      for (size_t i = 0; i < got; i++){
        const uint8_t *s = buf + NS*i; long e = 0, x = 0;
        for (int k = 0; k < NS; k++) e += (long)L[k]*s[k];
        e = (125/M) * (e % M);
        for (int k = D-1; k >= 0; k--) x = x*5 + s[dd[k]] % 5;
        int y0 = s[j0] % 5, y1 = s[j1] % 5, y2 = s[j2] % 5;
        for (int t = 0; t < kk; t++){
          int *c = C[c0 + t];
          int ee = (int)((e + 25 * ((c[0]*y0 + c[1]*y1 + c[2]*y2) % 5)) % 125);
          uint32_t v = H[t][x] + (uint32_t)gp[ee]; if (v >= PC) v -= PC; H[t][x] = v;
        }
      }
      np += got;
    }
    for (int t = 0; t < kk; t++){
      uint32_t *h = H[t]; long stp = 1;
      for (int ax = 0; ax < D; ax++, stp *= 5)
        for (long hi = 0; hi < N; hi += 5*stp) for (long lo = 0; lo < stp; lo++){
          long b = hi + lo; uint64_t v[5], o[5];
          for (int x = 0; x < 5; x++) v[x] = h[b + x*stp];
          for (int k = 0; k < 5; k++){ uint64_t s = 0; for (int x = 0; x < 5; x++) s += v[x]*g5p[(k*x)%5]; o[k] = s % PC; }
          for (int k = 0; k < 5; k++) h[b + k*stp] = (uint32_t)o[k];
        }
      int *c = C[c0 + t];
      for (long i = 0; i < N; i++) if (h[i] == 0){
        int bb[NS] = {0}; long q = i; for (int k = 0; k < D; k++){ bb[dd[k]] = q % 5; q /= 5; }
        bb[j0] = c[0]; bb[j1] = c[1]; bb[j2] = c[2]; ztot++;
        for (int k = 0; k < NS; k++) fprintf(fz, "%s%d", k ? "," : "", (L[k] + (M/5)*bb[k]) % M);
        fprintf(fz, "\n");
      }
    }
    fflush(fz);
    fprintf(stderr, "chunks %d..%d done\n", c0, c0 + kk - 1);
  }
  fclose(fz);
  printf("M=%d L=%s j0=%d: %ld partitions, %d chunks, zeros %ld\n", M, argv[3], j0, np, nc, ztot);
  return 0;
}
