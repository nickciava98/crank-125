/* k62 (giro 60): verifica fino al limite di Sturm dell'identità S125.
   cnt[s][u] = #{5-nuclei di taglia s con u = Σ i²·c_i mod 5} (cariche c, Σc = 0, |κ| = (5/2)|c|² + Σ i c_i);
   b[t][q] = Σ_{k | t} e_{k mod 5}(q) per 5 ∤ t (eccesso delle collane, Lemma N), 0 se 5 | t;
   P[N][u][q] = Σ_{s+t=N} cnt[s][u] b[t][q] per N ≡ 4 (mod 5);  V_{α,j}[M][v] = Σ_{αu+jq ≡ v} P[5M+4][u][q];
   W[K][v] = Σ_i V[i][v]·a5(K−i).  Enunciato: per ogni α, j ∈ (Z/5)*, W[K][·] è costante in v per K ≡ 2,3,4 (mod 5).
   Controllo aggiuntivo: Z[K][v] = Σ_i V[i][v]·F(K−i), F = Π_j C(q^{25^j}), costante per K bersaglio, non costante fuori.
   Uso: ./sturm125 KMAX */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef __int128 i128;
typedef long long ll;
int main(int argc, char **argv) {
    int KMAX = atoi(argv[1]); int S = 5 * KMAX + 4;
    ll (*cnt)[5] = calloc(S + 1, sizeof *cnt);
    int R = (int)ceil(sqrt(2.0 * S / 5.0)) + 3;
    for (int c1 = -R; c1 <= R; c1++) for (int c2 = -R; c2 <= R; c2++) {
        double p2 = 2.5 * (c1 * (double)c1 + c2 * (double)c2) + c1 + 2 * c2;
        if (p2 - 4.0 * R > S + 50) continue;
        for (int c3 = -R; c3 <= R; c3++) for (int c4 = -R; c4 <= R; c4++) {
            ll c0 = -(ll)c1 - c2 - c3 - c4;
            ll sq = c0 * c0 + (ll)c1 * c1 + (ll)c2 * c2 + (ll)c3 * c3 + (ll)c4 * c4;
            ll sz = 5 * sq / 2 + c1 + 2 * c2 + 3 * c3 + 4 * c4;
            if (sz < 0 || sz > S) continue;
            int u = (int)((((ll)c1 + 4 * c2 + 9 * c3 + 16 * c4) % 5 + 5) % 5);
            cnt[sz][u]++;
        }
    }
    ll *a5 = calloc(S + 1, sizeof(ll));
    for (int s = 0; s <= S; s++) for (int u = 0; u < 5; u++) a5[s] += cnt[s][u];
    /* controllo a5 con la formula di GKS: a5(n) = Σ_{d | n+1} (d/5)(n+1)/d */
    int leg[5] = {0, 1, -1, -1, 1}; ll bad = 0;
    for (int n = 0; n <= S; n++) { ll v = 0; int m = n + 1; for (int d = 1; d <= m; d++) if (m % d == 0) v += leg[d % 5] * (ll)(m / d); if (v != a5[n]) bad++; }
    printf("nuclei: taglie <= %d, discordanze con la formula di a5: %lld\n", S, bad); fflush(stdout);
    int ex[5][5] = {{0,0,0,0,0},{1,0,0,0,0},{1,0,1,1,0},{0,1,0,0,1},{-1,0,0,0,0}};
    ll (*b)[5] = calloc(S + 1, sizeof *b);
    for (int k = 1; k <= S; k++) { if (k % 5 == 0) continue; for (int t = k; t <= S; t += k) if (t % 5) for (int q = 0; q < 5; q++) b[t][q] += ex[k % 5][q]; }
    int NM = KMAX + 1;
    ll (*P)[5][5] = calloc(NM, sizeof *P);
    for (int M = 0; M < NM; M++) {
        int N = 5 * M + 4;
        for (int s = 0; s <= N; s++) { int t = N - s; if (t % 5 == 0) continue;
            for (int u = 0; u < 5; u++) { ll x = cnt[s][u]; if (!x) continue;
                for (int q = 0; q < 5; q++) P[M][u][q] += x * b[t][q]; } }
    }
    printf("P calcolato (M <= %d)\n", KMAX); fflush(stdout);
    /* F = Π_j C(q^{25^j}) per il controllo sui bersagli */
    ll *F = calloc(NM, sizeof(ll)); F[0] = 1;
    for (ll sc = 1; sc < NM; sc *= 25) {
        ll *G = calloc(NM, sizeof(ll));
        for (int i = 0; i < NM; i++) if (F[i]) for (ll s = 0; i + s * sc < NM; s++) G[i + s * sc] += F[i] * a5[s];
        memcpy(F, G, NM * sizeof(ll)); free(G);
    }
    int fails = 0, ctrlfails = 0, ctrlnon = 0;
    i128 (*W)[5] = malloc(NM * sizeof *W);
    for (int al = 1; al < 5; al++) for (int j = 1; j < 5; j++) {
        ll (*V)[5] = calloc(NM, sizeof *V);
        for (int M = 0; M < NM; M++) for (int u = 0; u < 5; u++) for (int q = 0; q < 5; q++) V[M][(al * u + j * q) % 5] += P[M][u][q];
        int firstbad = -1, nz = 0;
        for (int K = 0; K < NM; K++) {
            if (K % 5 < 2) continue;
            i128 w[5] = {0, 0, 0, 0, 0};
            for (int i = 0; i <= K; i++) { ll c = a5[K - i]; if (!c) continue; for (int v = 0; v < 5; v++) w[v] += (i128)V[i][v] * c; }
            if (!(w[0] == w[1] && w[1] == w[2] && w[2] == w[3] && w[3] == w[4])) { if (firstbad < 0) firstbad = K; fails++; }
            if (w[0] != 0) nz++;
        }
        /* controllo con F su K <= 200: costante ai bersagli, mai fuori */
        for (int K = 0; K < NM && K <= 200; K++) {
            i128 z[5] = {0, 0, 0, 0, 0};
            for (int i = 0; i <= K; i++) { ll c = F[K - i]; if (!c) continue; for (int v = 0; v < 5; v++) z[v] += (i128)V[i][v] * c; }
            int eq = (z[0] == z[1] && z[1] == z[2] && z[2] == z[3] && z[3] == z[4]);
            if (K % 5 >= 2 && !eq) ctrlfails++;
            if (K % 5 < 2 && eq) ctrlnon++;
        }
        printf("α=%d j=%d: K <= %d con K ≡ 2,3,4: prima discordanza %d; K con W non nullo %d\n", al, j, KMAX, firstbad, nz);
        fflush(stdout); free(V);
    }
    printf("TOTALE discordanze: %d; controllo con F (K <= 200): bersagli falliti %d, non bersagli costanti %d\n", fails, ctrlfails, ctrlnon);
    return 0;
}
