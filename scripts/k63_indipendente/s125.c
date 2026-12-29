/* Punto 4: [q^K](V C) = 0 per K = 2,3,4 mod 5, aritmetica esatta in Z[Z/5].
   uso: ./s125 KMAX NTHREADS */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

typedef long long ll;
typedef __int128 i128;
static int KMAX, NMAX, NT;
static ll *A;   /* A[n*5+r], r = sum i^2 c_i mod 5 */
static ll *Bx;  /* Bx[t*5+v], excess from Lemma N */
static ll *P;   /* P[M*25 + r*5 + v] = [q^{5M+4}] A*Bx */
static ll *Cc;  /* a5(n) */

static int leg5(ll d) { int r = d % 5; return r == 0 ? 0 : ((r == 1 || r == 4) ? 1 : -1); }

static void *worker(void *arg) {
    long id = (long)arg;
    for (int M = id; M <= KMAX; M += NT) {
        int N = 5 * M + 4;
        ll acc[25]; memset(acc, 0, sizeof acc);
        for (int n = 0; n < N; n++) {
            int t = N - n;
            if (t % 5 == 0) continue;
            const ll *a = A + (ll)n * 5, *b = Bx + (ll)t * 5;
            for (int r = 0; r < 5; r++) if (a[r])
                for (int v = 0; v < 5; v++) acc[r * 5 + v] += a[r] * b[v];
        }
        memcpy(P + (ll)M * 25, acc, sizeof acc);
    }
    return NULL;
}

int main(int argc, char **argv) {
    KMAX = atoi(argv[1]); NT = atoi(argv[2]);
    NMAX = 5 * KMAX + 4;
    A = calloc((size_t)(NMAX + 1) * 5, sizeof(ll));
    Bx = calloc((size_t)(NMAX + 1) * 5, sizeof(ll));
    P = calloc((size_t)(KMAX + 1) * 25, sizeof(ll));
    Cc = calloc((size_t)(NMAX + 1), sizeof(ll));
    for (int n = 0; n <= NMAX; n++) {
        ll m = n + 1, s = 0;
        for (ll d = 1; d * d <= m; d++) if (m % d == 0) {
            s += leg5(d) * (m / d);
            if (d * d != m) s += leg5(m / d) * d;
        }
        Cc[n] = s;
    }
    /* cores: x = c + v, |x|^2 = 2(n+1)/5 */
    double lim = 2.0 * (NMAX + 1) / 5.0;
    int R = (int)ceil(sqrt(lim)) + 2;
    double v[5]; for (int i = 0; i < 5; i++) v[i] = (i - 2) / 5.0;
    for (int c0 = -R; c0 <= R; c0++) {
        double s0 = (c0 + v[0]) * (c0 + v[0]); if (s0 > lim + 1) continue;
        for (int c1 = -R; c1 <= R; c1++) {
            double s1 = s0 + (c1 + v[1]) * (c1 + v[1]); if (s1 > lim + 1) continue;
            for (int c2 = -R; c2 <= R; c2++) {
                double s2 = s1 + (c2 + v[2]) * (c2 + v[2]); if (s2 > lim + 1) continue;
                for (int c3 = -R; c3 <= R; c3++) {
                    double s3 = s2 + (c3 + v[3]) * (c3 + v[3]); if (s3 > lim + 1) continue;
                    ll c4 = -(ll)(c0 + c1 + c2 + c3);
                    ll q2 = (ll)c0*c0 + (ll)c1*c1 + (ll)c2*c2 + (ll)c3*c3 + c4*c4;
                    ll num = 5 * q2 + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * c4);
                    ll n = num / 2;
                    if (n > NMAX) continue;
                    int r = (int)((((ll)c1 + 4 * c2 + 9 * c3 + 16 * c4) % 5 + 5) % 5);
                    A[n * 5 + r]++;
                }
            }
        }
    }
    int coreok = 1;
    for (int n = 0; n <= NMAX; n++) {
        ll s = 0; for (int r = 0; r < 5; r++) s += A[n * 5 + r];
        if (s != Cc[n]) { coreok = 0; printf("core mismatch n=%d %lld %lld\n", n, s, Cc[n]); break; }
    }
    printf("cores vs a5 up to n=%d: %s\n", NMAX, coreok ? "PASS" : "FAIL");
    /* Lemma N excess e_k(v) */
    int e[5][5]; memset(e, 0, sizeof e);
    e[1][0] = 1; e[4][0] = -1; e[2][0] = e[2][2] = e[2][3] = 1; e[3][1] = e[3][4] = 1;
    for (int k = 1; k <= NMAX; k++) if (k % 5)
        for (int t = k; t <= NMAX; t += k) if (t % 5)
            for (int vv = 0; vv < 5; vv++) Bx[(ll)t * 5 + vv] += e[k % 5][vv];
    pthread_t th[16];
    for (long i = 0; i < NT; i++) pthread_create(&th[i], NULL, worker, (void *)i);
    for (int i = 0; i < NT; i++) pthread_join(th[i], NULL);
    /* for each (alpha, j): W[K][s] = sum_M V[M][s] C[K-M] */
    int fails = 0; ll nonzero01 = 0, tot01 = 0;
    i128 *V = malloc(sizeof(i128) * (KMAX + 1) * 5);
    for (int al = 1; al <= 4; al++) for (int j = 1; j <= 4; j++) {
        for (int M = 0; M <= KMAX; M++) {
            for (int s = 0; s < 5; s++) V[M * 5 + s] = 0;
            for (int r = 0; r < 5; r++) for (int vv = 0; vv < 5; vv++)
                V[M * 5 + (al * r + j * vv) % 5] += P[(ll)M * 25 + r * 5 + vv];
        }
        int firstfail = -1;
        for (int K = 0; K <= KMAX; K++) {
            i128 W[5] = {0, 0, 0, 0, 0};
            for (int M = 0; M <= K; M++) {
                ll c = Cc[K - M];
                for (int s = 0; s < 5; s++) W[s] += V[M * 5 + s] * c;
            }
            int eq = (W[0] == W[1] && W[1] == W[2] && W[2] == W[3] && W[3] == W[4]);
            if (K % 5 >= 2) { if (!eq) { fails++; if (firstfail < 0) firstfail = K; } }
            else { tot01++; if (!eq) nonzero01++; }
        }
        printf("(alpha,j)=(%d,%d): K=2,3,4 mod 5 up to %d: %s\n", al, j, KMAX,
               firstfail < 0 ? "PASS" : "FAIL");
    }
    printf("TOTAL failures (K=2,3,4 mod 5): %d\n", fails);
    printf("control K=0,1 mod 5: nonzero in %lld of %lld (pair,K) cases\n", nonzero01, tot01);
    return 0;
}
