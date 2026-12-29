/* Exact confirmation of candidates: for every vector a (15 integers) in the input file, the histogram of a.S mod M
   over all partitions in the dump (exact integer counts, no field arithmetic).  Prints a and EQUI / NOT.
   usage: p15check dump.bin M candidates.txt                                                               */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#define NS 15
#define MAXC 4096
int main(int argc, char **argv){
  if (argc < 4){ fprintf(stderr, "usage\n"); return 1; }
  int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st); long np = st.st_size / NS;
  const uint8_t *S = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  int M = atoi(argv[2]); FILE *f = fopen(argv[3], "r");
  static int A[MAXC][NS]; int na = 0; char line[512];
  while (na < MAXC && fgets(line, sizeof line, f)){
    char *t = line; for (int k = 0; k < NS; k++){ A[na][k] = (int)strtol(t, &t, 10); if (*t == ',') t++; } na++; }
  long long *H = calloc((size_t)na * M, sizeof(long long));
  for (long i = 0; i < np; i++){
    const uint8_t *s = S + NS*i;
    for (int c = 0; c < na; c++){ long e = 0; for (int k = 0; k < NS; k++) e += (long)A[c][k]*s[k]; H[(size_t)c*M + e % M]++; }
  }
  int ne = 0;
  for (int c = 0; c < na; c++){
    int eq = 1; for (int r = 1; r < M; r++) if (H[(size_t)c*M + r] != H[(size_t)c*M]) eq = 0;
    ne += eq;
    for (int k = 0; k < NS; k++) printf("%s%d", k ? "," : "", A[c][k]);
    printf(" %s", eq ? "EQUI" : "NOT"); if (M == 5){ for (int r = 0; r < M; r++) printf(" %lld", H[(size_t)c*M + r]); } printf("\n");
  }
  fprintf(stderr, "%d candidates, %d equidistributed mod %d (%ld partitions)\n", na, ne, M, np);
  return 0;
}
