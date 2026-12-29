/* Referee: ricalcolo indipendente di [q^K] V(q) C(q) in F_p (p = 1 mod 5, w radice quinta primitiva di 1).
   A_a[s] = sum_{5-nuclei di taglia s} w^{a Q(c)},  B_j[t] = sum_{k | t} psi_j(k) (5 non | t),
   V[M] = [q^{5M+4}] A_a B_j,  C[s] = a5(s) = numero di 5-nuclei di taglia s,  W[K] = sum_i V[i] C[K-i].
   Uso: ./ref_fp KMAX p w */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef long long ll;
static u64 P;
static u64 mulm(u64 a, u64 b) { return (u64)((unsigned __int128)a * b % P); }
int main(int argc, char **argv) {
    int KMAX = atoi(argv[1]); P = strtoull(argv[2], 0, 10); u64 w = strtoull(argv[3], 0, 10);
    int S = 5 * KMAX + 4;
    u64 wp[5]; wp[0] = 1; for (int i = 1; i < 5; i++) wp[i] = mulm(wp[i - 1], w);
    ll (*cnt)[5] = calloc(S + 1, sizeof *cnt);
    int R = (int)sqrt(2.0 * (S + 1) / 5.0) + 2;
    for (int c1 = -R; c1 <= R; c1++) for (int c2 = -R; c2 <= R; c2++) for (int c3 = -R; c3 <= R; c3++) for (int c4 = -R; c4 <= R; c4++) {
        ll c0 = -(ll)c1 - c2 - c3 - c4;
        ll sz = (5 * (c0 * c0 + (ll)c1 * c1 + (ll)c2 * c2 + (ll)c3 * c3 + (ll)c4 * c4)) / 2 + c1 + 2 * c2 + 3 * c3 + 4 * c4;
        if (sz > S) continue;
        int u = (int)(((c1 + 4 * c2 + 4 * c3 + c4) % 5 + 5) % 5);   /* i^2 mod 5 = 0,1,4,4,1 */
        cnt[sz][u]++;
    }
    /* copertura: a5 contro la funzione generatrice E(q^5)^5/E(q) calcolata come serie */
    ll *a5 = calloc(S + 1, sizeof(ll)); for (int s = 0; s <= S; s++) for (int u = 0; u < 5; u++) a5[s] += cnt[s][u];
    {   /* serie di E(q^5)^5 / E(q) mod P, confronto */
        u64 *g = calloc(S + 1, sizeof(u64)); g[0] = 1;
        for (int n = 1; n <= S; n++) for (int i = n; i <= S; i++) g[i] = (g[i] + g[i - n]) % P;          /* 1/E(q) */
        for (int r = 0; r < 5; r++) for (int n = 5; n <= S; n += 5) for (int i = S; i >= n; i--) g[i] = (g[i] + P - g[i - n]) % P; /* *E(q^5)^5 */
        int bad = 0; for (int s = 0; s <= S; s++) if ((u64)(a5[s] % (ll)P) != g[s]) bad++;
        printf("copertura nuclei (taglie <= %d) contro E(q^5)^5/E(q): discordanze %d\n", S, bad); free(g);
    }
    int ex[5][5] = {{0,0,0,0,0},{1,0,0,0,0},{1,0,1,1,0},{0,1,0,0,1},{-1,0,0,0,0}};
    u64 *A = malloc((S + 1) * sizeof(u64)), *B = malloc((S + 1) * sizeof(u64)), *V = malloc((KMAX + 1) * sizeof(u64));
    int total_bad = 0;
    for (int al = 1; al < 5; al++) for (int j = 1; j < 5; j++) {
        u64 psi[5] = {0, 0, 0, 0, 0};
        for (int r = 1; r < 5; r++) { ll acc = 0; u64 x = 0; for (int v = 0; v < 5; v++) { if (ex[r][v] > 0) x = (x + wp[(j * v) % 5]) % P; if (ex[r][v] < 0) x = (x + P - wp[(j * v) % 5]) % P; } psi[r] = x; (void)acc; }
        for (int s = 0; s <= S; s++) { u64 x = 0; for (int u = 0; u < 5; u++) x = (x + mulm((u64)cnt[s][u] % P, wp[(al * u) % 5])) % P; A[s] = x; }
        for (int t = 0; t <= S; t++) B[t] = 0;
        for (int k = 1; k <= S; k++) if (k % 5) for (int t = k; t <= S; t += k) if (t % 5) B[t] = (B[t] + psi[k % 5]) % P;
        for (int M = 0; M <= KMAX; M++) { int N = 5 * M + 4; unsigned __int128 acc = 0; for (int s = 0; s <= N; s++) { acc += (unsigned __int128)A[s] * B[N - s]; if ((s & 1023) == 0) acc %= P; } V[M] = (u64)(acc % P); }
        int bad = 0, nzoff = 0, first = -1;
        for (int K = 0; K <= KMAX; K++) {
            unsigned __int128 acc = 0; for (int i = 0; i <= K; i++) { acc += (unsigned __int128)V[i] * (u64)(a5[K - i] % (ll)P); if ((i & 1023) == 0) acc %= P; }
            u64 x = (u64)(acc % P);
            if (K % 5 >= 2) { if (x) { bad++; if (first < 0) first = K; } } else if (x) nzoff++;
        }
        printf("a=%d j=%d: K<=%d bersaglio non nulli %d (primo %d); K = 0,1 mod 5 non nulli %d\n", al, j, KMAX, bad, first, nzoff); fflush(stdout);
        total_bad += bad;
    }
    printf("TOTALE bersagli non nulli: %d\n", total_bad);
    return 0;
}
