/* Pair tester for row 6 (Theorem G at level t): find (a, b) with sum_j T[a][j] W[b][j] = 0 mod p1 and mod p2.
   Primes p < 2^14: 11 products < 2^28 sum below 2^32 (needs J + 1 <= 15).  Divisibility by an odd p:
   x = 0 mod p  <=>  (uint32)(x * pinv) <= (2^32 - 1) / p,  pinv = p^(-1) mod 2^32 (Granlund-Montgomery).
   T1, T2: na x K row-major; W1t, W2t: K x nb (transposed).  Hits written to out (pairs ia, ib), at most cap.
   Returns the number of hits (or -1 if cap overflows). */
#include <stdint.h>
#include <stdlib.h>

#define CH 1024

static uint32_t inv32(uint32_t p) {
    uint32_t x = p;                       /* Newton: x = p^(-1) mod 2^k, doubling k */
    for (int i = 0; i < 5; i++) x *= 2u - p * x;
    return x;
}

long pairtest(int K, long na, long nb, const uint32_t *T1, const uint32_t *T2, const uint32_t *W1t,
              const uint32_t *W2t, uint32_t p1, uint32_t p2, int64_t *out, long cap) {
    const uint32_t i1 = inv32(p1), l1 = 0xFFFFFFFFu / p1, i2 = inv32(p2), l2 = 0xFFFFFFFFu / p2;
    long nh = 0;
    uint32_t acc[CH];
    for (long b0 = 0; b0 < nb; b0 += CH) {
        long m = nb - b0 < CH ? nb - b0 : CH;
        for (long a = 0; a < na; a++) {
            const uint32_t *ta = T1 + a * K;
            for (long q = 0; q < m; q++) acc[q] = 0;
            for (int j = 0; j < K; j++) {
                const uint32_t tj = ta[j], *w = W1t + (long)j * nb + b0;
                for (long q = 0; q < m; q++) acc[q] += tj * w[q];
            }
            uint32_t any = 0;
            for (long q = 0; q < m; q++) any |= (acc[q] * i1 <= l1);
            if (!any) continue;
            for (long q = 0; q < m; q++) {
                if (acc[q] * i1 > l1) continue;
                uint32_t s = 0;
                for (int j = 0; j < K; j++) s += T2[a * K + j] * W2t[(long)j * nb + b0 + q];
                if (s * i2 > l2) continue;
                if (nh >= cap) return -1;
                out[2 * nh] = a; out[2 * nh + 1] = b0 + q; nh++;
            }
        }
    }
    return nh;
}
