/* Lifts of a line to the next level, from the statistics written by p15dump.
   For a vector L (mod M/5 survivor, given as integers mod M) tests every a = L + (M/5) b, b in F_5^15 with
   b[j0] = 0 (b and b + t Lbar give Galois-equivalent statistics when Lbar[j0] != 0, since (1 + (M/5) t) is a unit):
       T(b) = sum_lambda g^{(125/M)(L.S mod M) + 25 b.S}  in F_P, g of order 125.
   b[j1], b[j2] are fixed per table (25 tables), the other 12 coordinates by a 12-dimensional DFT of size 5.
   T(b) != 0 proves a not equidistributed mod M (evaluation principle).  Zeros are printed as full vectors a mod M.
   usage: p15lift dump.bin P g M L0,..,L14 j0 j1 j2 zeros.txt                                                  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#define NS 15
#define PC 1073740501ULL   /* the prime of the runs, as a constant: 5 products < 5*2^60 < 2^64 */
#define D 12
int main(int argc, char **argv){
  if (argc < 10){ fprintf(stderr, "usage\n"); return 1; }
  int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
  long np = st.st_size / NS;
  const uint8_t *S = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  uint64_t P = strtoull(argv[2], 0, 10), g = strtoull(argv[3], 0, 10); int M = atoi(argv[4]);
  int L[NS]; { char *t = argv[5]; for (int k = 0; k < NS; k++){ L[k] = (int)strtol(t, &t, 10); if (*t == ',') t++; } }
  int j0 = atoi(argv[6]), j1 = atoi(argv[7]), j2 = atoi(argv[8]);
  int dd[D], nd = 0; for (int k = 0; k < NS; k++) if (k != j0 && k != j1 && k != j2) dd[nd++] = k;
  uint64_t gp[125], g5p[5]; gp[0] = 1; for (int i = 1; i < 125; i++) gp[i] = gp[i-1]*g % P;
  if (P != PC || gp[124]*g % P != 1 || gp[25] == 1){ fprintf(stderr, "g has not order 125\n"); return 1; }
  for (int i = 0; i < 5; i++) g5p[i] = gp[25*i];
  long N = 1; for (int k = 0; k < D; k++) N *= 5;
  uint32_t *H = malloc(N * sizeof(uint32_t)); uint32_t *idx = malloc(np * sizeof(uint32_t)); uint8_t *e0 = malloc(np);
  for (long i = 0; i < np; i++){
    const uint8_t *s = S + NS*i; long e = 0, x = 0;
    for (int k = 0; k < NS; k++) e += (long)L[k]*s[k];
    e0[i] = (uint8_t)((125/M) * (e % M) % 125);
    for (int k = D-1; k >= 0; k--) x = x*5 + s[dd[k]] % 5;
    idx[i] = (uint32_t)x;
  }
  FILE *f = fopen(argv[9], "w"); long ztot = 0;
  for (int b1 = 0; b1 < 5; b1++) for (int b2 = 0; b2 < 5; b2++){
    for (long i = 0; i < N; i++) H[i] = 0;
    for (long i = 0; i < np; i++){
      const uint8_t *s = S + NS*i;
      int e = (e0[i] + 25 * ((b1*s[j1] + b2*s[j2]) % 5)) % 125;
      uint64_t v = H[idx[i]] + gp[e]; if (v >= P) v -= P; H[idx[i]] = (uint32_t)v;
    }
    long stp = 1;
    for (int ax = 0; ax < D; ax++, stp *= 5)
      for (long hi = 0; hi < N; hi += 5*stp) for (long lo = 0; lo < stp; lo++){
        long b = hi + lo; uint64_t v[5], o[5];
        for (int x = 0; x < 5; x++) v[x] = H[b + x*stp];
        for (int k = 0; k < 5; k++){ uint64_t s = 0; for (int x = 0; x < 5; x++) s += v[x]*g5p[(k*x)%5]; o[k] = s % PC; }
        for (int k = 0; k < 5; k++) H[b + k*stp] = (uint32_t)o[k];
      }
    for (long i = 0; i < N; i++) if (H[i] == 0){
      int bb[NS] = {0}; long t = i; for (int k = 0; k < D; k++){ bb[dd[k]] = t % 5; t /= 5; }
      bb[j1] = b1; bb[j2] = b2; ztot++;
      for (int k = 0; k < NS; k++) fprintf(f, "%s%d", k ? "," : "", (L[k] + (M/5)*bb[k]) % M);
      fprintf(f, "\n");
    }
  }
  fclose(f);
  printf("M=%d L=%s j0=%d: %ld partitions, zeros %ld\n", M, argv[5], j0, np, ztot);
  return 0;
}
