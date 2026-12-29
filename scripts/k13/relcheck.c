/* Counts the partitions in a dump violating u1.S = const and u2.S = const mod 5 (relations of lr_jobs.py). */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int main(int argc, char **argv){
  int U1[15] = {0,0,0,0,0,0,0,0,1,2,1,3,1,0,0}, U2[15] = {0,0,0,0,0,0,0,0,3,1,2,2,0,1,0};
  FILE *f = fopen(argv[1], "rb"); static uint8_t b[15 << 20]; size_t got; long n = 0, h1[5] = {0}, h2[5] = {0};
  while ((got = fread(b, 15, 1 << 20, f)) > 0){ for (size_t i = 0; i < got; i++){ int a = 0, c = 0;
    for (int k = 0; k < 15; k++){ a += U1[k]*b[15*i+k]; c += U2[k]*b[15*i+k]; } h1[a % 5]++; h2[c % 5]++; } n += got; }
  printf("%s: %ld partitions; u1.S mod 5:", argv[1], n); for (int r = 0; r < 5; r++) printf(" %ld", h1[r]);
  printf("; u2.S mod 5:"); for (int r = 0; r < 5; r++) printf(" %ld", h2[r]); printf("\n"); return 0; }
