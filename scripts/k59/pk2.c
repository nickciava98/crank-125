/* Pair tester (NEON, blocked) for row 6: find (a, b) with sum_j T[a][j] W[b][j] = 0 mod p1 and mod p2, j < K <= 15.
   Same contract as pk.c (pairtest), 8 rows of T against 4 columns of W per step.
   x = 0 mod p  <=>  (uint32)(x * pinv) <= (2^32 - 1) / p  (p odd, pinv = p^(-1) mod 2^32).
   T1, T2: na x K row-major; W1t, W2t: K x nb (transposed).  Hits (ia, ib) in out, at most cap; returns count or -1. */
#include <stdint.h>
#include <stdlib.h>
#include <arm_neon.h>

#define AB 8
#define CH 2048

static uint32_t inv32(uint32_t p) {
    uint32_t x = p;
    for (int i = 0; i < 5; i++) x *= 2u - p * x;
    return x;
}

long pairtest(int K, long na, long nb, const uint32_t *T1, const uint32_t *T2, const uint32_t *W1t,
              const uint32_t *W2t, uint32_t p1, uint32_t p2, int64_t *out, long cap) {
    const uint32_t i1 = inv32(p1), l1 = 0xFFFFFFFFu / p1, i2 = inv32(p2), l2 = 0xFFFFFFFFu / p2;
    const uint32x4_t vl1 = vdupq_n_u32(l1);
    long nh = 0;
    long nbp = (nb + 3) & ~3L;
    /* padded copy of W1t: K x nbp (padding columns are 0; their hits are discarded below) */
    uint32_t *W = malloc(sizeof(uint32_t) * K * nbp);
    if (!W) return -2;
    for (int j = 0; j < K; j++)
        for (long b = 0; b < nbp; b++) W[j * nbp + b] = b < nb ? W1t[(long)j * nb + b] : 0;
    for (long b0 = 0; b0 < nbp; b0 += CH) {
        long be = b0 + CH < nbp ? b0 + CH : nbp;
        for (long a0 = 0; a0 < na; a0 += AB) {
            int ma = na - a0 < AB ? (int)(na - a0) : AB;
            uint32_t ta[AB][16];
            for (int r = 0; r < AB; r++)
                for (int j = 0; j < K; j++) ta[r][j] = r < ma ? T1[(a0 + r) * K + j] : 1;
            for (long b = b0; b < be; b += 4) {
                uint32x4_t w[16];
                for (int j = 0; j < K; j++) w[j] = vld1q_u32(W + j * nbp + b);
                uint32x4_t any = vdupq_n_u32(0);
                uint32x4_t m[AB];
                for (int r = 0; r < AB; r++) {
                    uint32x4_t acc = vmulq_n_u32(w[0], ta[r][0]);
                    for (int j = 1; j < K; j++) acc = vmlaq_n_u32(acc, w[j], ta[r][j]);
                    m[r] = vcleq_u32(vmulq_n_u32(acc, i1), vl1);
                    any = vorrq_u32(any, m[r]);
                }
                if (vmaxvq_u32(any) == 0) continue;
                for (int r = 0; r < ma; r++) {
                    uint32_t mm[4];
                    vst1q_u32(mm, m[r]);
                    for (int q = 0; q < 4; q++) {
                        long bb = b + q;
                        if (!mm[q] || bb >= nb) continue;
                        long a = a0 + r;
                        uint32_t s = 0;
                        for (int j = 0; j < K; j++) s += T2[a * K + j] * W2t[(long)j * nb + bb];
                        if (s * i2 > l2) continue;
                        if (nh >= cap) { free(W); return -1; }
                        out[2 * nh] = a; out[2 * nh + 1] = bb; nh++;
                    }
                }
            }
        }
    }
    free(W);
    return nh;
}
