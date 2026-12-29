/* R1(K) by direct enumeration of (kappa', nu, k, m, pi) for K<=KMAX, and Lemma N for k<=60.
   kappa': 5-cores from charge vectors; m: canonical necklace representatives (min 0, sum k, sum i m_i = 0 mod 5);
   pi: weight p(|pi|). L = Q(c(kappa')) + Q(m). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define KMAX 40
#define NN (5*KMAX+4)
static long long D[NN + 1][5];      /* necklace reps with k parts by Q(m) */
static long long qcore[NN + 1][5], ncore[NN + 1];
static long long p[NN + 1];
static int mod5(long long x) { int r = (int)(x % 5); return r < 0 ? r + 5 : r; }

int main(void) {
    p[0] = 1; for (int k = 1; k <= NN; k++) for (int n = k; n <= NN; n++) p[n] += p[n - k];
    int Bx = 14;
    for (int a = -Bx; a <= Bx; a++) for (int b = -Bx; b <= Bx; b++) for (int c = -Bx; c <= Bx; c++) for (int d = -Bx; d <= Bx; d++) {
        long long n[5] = {-(a + b + c + d), a, b, c, d}, sq = 0, lin = 0, qq = 0;
        for (int i = 0; i < 5; i++) { sq += n[i] * n[i]; lin += i * n[i]; qq += (long long)i * i * n[i]; }
        long long sz = 5 * sq / 2 + lin;
        if (sz <= NN) { ncore[sz]++; qcore[sz][mod5(qq)]++; }
    }
    /* box check: a core of size<=NN has |n_i|<= sqrt(2*(NN+...)/5); verify against E(q^5)^5/E(q) */
    long long C[NN + 1]; memset(C, 0, sizeof C);
    { /* C = E(q^5)^5 * P(q) */
        long long E5[NN + 1]; memset(E5, 0, sizeof E5); E5[0] = 1;
        for (int t = 0; t < 5; t++) for (int k = 5; k <= NN; k += 5) for (int n = NN; n >= k; n--) E5[n] -= E5[n - k];
        for (int n = 0; n <= NN; n++) for (int j = 0; j <= n; j++) C[n] += E5[j] * p[n - j];
    }
    int cm = 0; for (int n = 0; n <= NN; n++) if (C[n] != ncore[n]) cm++;
    printf("core counts vs E(q^5)^5/E(q) up to %d: mismatches %d\n", NN, cm);
    /* necklace reps */
    for (int k = 1; k <= NN; k++) {
        if (k % 5 == 0) continue;
        long long min0 = 0;
        for (int m0 = 0; m0 <= k; m0++) for (int m1 = 0; m0 + m1 <= k; m1++) for (int m2 = 0; m0 + m1 + m2 <= k; m2++)
            for (int m3 = 0; m0 + m1 + m2 + m3 <= k; m3++) {
                int m4 = k - m0 - m1 - m2 - m3;
                if (m0 && m1 && m2 && m3 && m4) continue;
                min0++;
                if (mod5(m1 + 2 * m2 + 3 * m3 + 4 * m4) != 0) continue;
                D[k][mod5(m1 + 4 * m2 + 9 * m3 + 16 * m4)]++;
            }
        long long tot = 0; for (int v = 0; v < 5; v++) tot += D[k][v];
        if (k <= 60) {
            /* Lemma N */
            static const int e[5][5] = {{0}, {1, 0, 0, 0, 0}, {1, 0, 1, 1, 0}, {0, 1, 0, 0, 1}, {-1, 0, 0, 0, 0}};
            int r = k % 5, ok = 1; long long u = D[k][0] - e[r][0];
            for (int v = 0; v < 5; v++) if (D[k][v] - e[r][v] != u) ok = 0;
            printf("LemmaN k=%d: D=(%lld,%lld,%lld,%lld,%lld) total=%lld (k^3+5k)/6=%lld min0vecs=%lld=5*total:%s u_k=%lld %s\n", k,
                   D[k][0], D[k][1], D[k][2], D[k][3], D[k][4], tot, ((long long)k * k * k + 5LL * k) / 6, min0, min0 == 5 * tot ? "yes" : "NO", u, ok ? "OK" : "FAIL");
        } else if (tot != ((long long)k * k * k + 5LL * k) / 6) printf("necklace total FAIL k=%d\n", k);
    }
    for (int K = 0; K <= KMAX; K++) {
        int N = 5 * K + 4; long long L[5] = {0}, tot = 0;
        for (int s = 0; s <= N; s++) for (int nu = 1; nu <= N - s; nu++) { if (nu % 5 == 0) continue;
            for (int k = 1; nu * k <= N - s; k++) { if (k % 5 == 0) continue;
                int rest = N - s - nu * k; if (rest % 5) continue; long long w = p[rest / 5];
                for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) L[(a + b) % 5] += qcore[s][a] * D[k][b] * w;
            } }
        for (int a = 0; a < 5; a++) tot += L[a];
        int eq = L[0] == L[1] && L[1] == L[2] && L[2] == L[3] && L[3] == L[4];
        printf("R1 K=%d (K mod 5=%d) n=%d |R1|=%lld L classes %lld %lld %lld %lld %lld -> %s\n", K, K % 5, 25 * K + 24, tot, L[0], L[1], L[2], L[3], L[4], eq ? "EQUIDISTRIBUTED" : "not equidistributed");
    }
    return 0;
}
