// Enumerate partitions of n, compute the 15 statistics S(lambda), and run one of several modes.
// modes:
//   dump  n                         print S for every partition (validation against ref.py)
//   fft5  n relfile q outfile       histogram of reduced S mod 5, check relations, DFT mod q, write zero indices
//   count n M afile                 exact class counts of a.S mod M for each vector a in afile
//   lift  n relfile afile q outfile per mod-5 vector a0 in afile: test all lifts a0+5u (mod 25) via DFT mod q
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

#define NT 3
#ifdef CELL16
typedef uint16_t cell_t;
#else
typedef uint32_t cell_t;
#endif
#define MAXN 130
static int N;
static int MODE;

// ---------- core length table ----------
#define CR 12
#define CW (2 * CR + 1)
static int8_t coretab[CW * CW * CW * CW];
static int core_len(const int c[5]) {
    int K = 40, B0 = 5 * K, pos[400], m = 0;
    for (int r = 0; r < 5; r++)
        for (int j = 0; j < K + c[r]; j++) pos[m++] = r + 5 * j;
    if (m != B0) { fprintf(stderr, "core bead count\n"); exit(1); }
    // sort descending
    for (int i = 1; i < m; i++) { int x = pos[i], j = i - 1; while (j >= 0 && pos[j] < x) { pos[j + 1] = pos[j]; j--; } pos[j + 1] = x; }
    int len = 0;
    for (int i = 1; i <= m; i++) if (pos[i - 1] - (B0 - i) > 0) len++;
    return len;
}
static void build_core_table(void) {
    int c[5];
    for (c[0] = -CR; c[0] <= CR; c[0]++)
        for (c[1] = -CR; c[1] <= CR; c[1]++)
            for (c[2] = -CR; c[2] <= CR; c[2]++)
                for (c[3] = -CR; c[3] <= CR; c[3]++) {
                    c[4] = -(c[0] + c[1] + c[2] + c[3]);
                    int idx = (((c[0] + CR) * CW + c[1] + CR) * CW + c[2] + CR) * CW + c[3] + CR;
                    if (c[4] < -CR || c[4] > CR) { coretab[idx] = -1; continue; }
                    coretab[idx] = (int8_t)core_len(c);
                }
}

// ---------- relations ----------
static int KD, KEEP[15], ND, DROP[15], DCONST[15], DCOEF[15][15];
static void read_rel(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    if (fscanf(f, "%d", &KD) != 1) exit(1);
    for (int i = 0; i < KD; i++) if (fscanf(f, "%d", &KEEP[i]) != 1) exit(1);
    ND = 0;
    int D;
    while (fscanf(f, "%d", &D) == 1) {
        DROP[ND] = D; if (fscanf(f, "%d", &DCONST[ND]) != 1) exit(1);
        for (int i = 0; i < 15; i++) if (fscanf(f, "%d", &DCOEF[ND][i]) != 1) exit(1);
        ND++;
    }
    fclose(f);
}
static uint64_t pw5[20];
static uint32_t ZQ[5];
static uint64_t relfail = 0;

static inline int md(long x, int m) { long r = x % m; return (int)(r < 0 ? r + m : r); }

// ---------- per-mode state ----------
static cell_t *H;       // fft5 histogram / lift accumulators
static int NA, AM;        // count mode
static int AV[2000][15];
static uint64_t (*CNT)[25];  // per thread counts [NT][NA][M] flattened
static uint64_t *CNTT[NT];
// lift mode
static int A0[15];
static uint32_t Q, ZP[25]; // zeta25 powers mod Q? (we use zeta5 powers of a primitive 5th root)
static uint32_t *G;        // lift: array of 5 * 5^KD entries mod Q (as sums), r-major

static void leaf(int tid, const int *S);

// ---------- enumeration ----------
typedef struct {
    int parts[MAXN]; int l0; int rem;
    int durf; int dist; int bg; int odd; long nlam; long sumsq; int bcnt[5];
} st_t;

static inline int cnt_res(int a, int b, int s) { // # i in [a,b] with i = s mod 5
    if (b < a) return 0;
    long hi = (long)b - s, lo = (long)a - 1 - s;
    long fh = hi >= 0 ? hi / 5 : -((-hi + 4) / 5);
    long fl = lo >= 0 ? lo / 5 : -((-lo + 4) / 5);
    return (int)(fh - fl);
}

static void emit(int tid, st_t *s) {
    int w = s->rem, l0 = s->l0, l = l0 + w;
    int S[15];
    // crank
    if (w == 0) S[0] = s->parts[0];
    else {
        int lo = 0, hi = l0; // count parts > w (parts non-increasing)
        while (lo < hi) { int mid = (lo + hi) / 2; if (s->parts[mid] > w) lo = mid + 1; else hi = mid; }
        S[0] = lo - w;
    }
    S[1] = l;
    S[2] = l0 ? s->parts[0] : (w ? 1 : 0);
    S[3] = l0 ? s->durf : (w ? 1 : 0);
    S[4] = w;
    S[5] = s->dist + (w > 0);
    // BG for ones at positions l0+1..l0+w : +1 if i odd, -1 if i even
    int nodd = cnt_res(l0 + 1, l0 + w, 1) + cnt_res(l0 + 1, l0 + w, 3) + 0; // placeholder (computed below)
    (void)nodd;
    int oddpos = 0;
    { int a = l0 + 1, b = l0 + w; if (b >= a) { oddpos = (b + 1) / 2 - a / 2; } }
    S[6] = s->bg + oddpos - (w - oddpos);
    S[7] = s->odd + w;
    S[8] = (int)(s->nlam + (long)w * l0 + (long)w * (w - 1) / 2);
    S[9] = (int)(s->sumsq + w);
    int B = l ? 5 * ((l + 4) / 5) : 5;
    int c[5];
    for (int r = 0; r < 5; r++) {
        // ones at i in [l0+1, l]: beta = 1 - i + B => residue r iff i = 1 - r mod 5
        // zeros at i in [l+1, B]: residue r iff i = -r mod 5
        c[r] = s->bcnt[r] + cnt_res(l0 + 1, l, md(1 - r, 5)) + cnt_res(l + 1, B, md(-r, 5)) - B / 5;
    }
    S[10] = c[0]; S[11] = c[1]; S[12] = c[2]; S[13] = c[3];
    for (int r = 0; r < 4; r++) if (c[r] < -CR || c[r] > CR) { fprintf(stderr, "charge range\n"); exit(1); }
    int ci = (((c[0] + CR) * CW + c[1] + CR) * CW + c[2] + CR) * CW + c[3] + CR;
    if (coretab[ci] < 0) { fprintf(stderr, "c4 range\n"); exit(1); }
    S[14] = coretab[ci];
    leaf(tid, S);
}

static void add_part(st_t *s, int k) {
    int i = s->l0 + 1; // position of the new part
    s->parts[s->l0] = k; s->l0 = i; s->rem -= k;
    if (k >= i) s->durf = i;
    if (i == 1 || s->parts[i - 2] != k) s->dist++;
    if (k & 1) { s->bg += (i & 1) ? 1 : -1; s->odd++; }
    s->nlam += (long)(i - 1) * k;
    s->sumsq += (long)k * k;
    s->bcnt[md(k - i, 5)]++;
}

static void rec(int tid, st_t *s) {
    emit(tid, s);
    int mx = s->rem < s->parts[s->l0 - 1] ? s->rem : s->parts[s->l0 - 1];
    for (int k = mx; k >= 2; k--) { st_t t = *s; add_part(&t, k); rec(tid, &t); }
}

// tasks: id 0 -> all ones; (k1) emit only; (k1,k2) rec
typedef struct { int k1, k2; } task_t;
static task_t TASKS[MAXN * MAXN]; static int NTASK; static int next_task = 0;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static void *worker(void *arg) {
    int tid = (int)(long)arg;
    for (;;) {
        pthread_mutex_lock(&mtx); int t = next_task++; pthread_mutex_unlock(&mtx);
        if (t >= NTASK) break;
        st_t s; memset(&s, 0, sizeof s); s.rem = N;
        if (TASKS[t].k1 == 0) { emit(tid, &s); continue; }
        add_part(&s, TASKS[t].k1);
        if (TASKS[t].k2 == 0) { emit(tid, &s); continue; }
        add_part(&s, TASKS[t].k2);
        rec(tid, &s);
    }
    return NULL;
}
static void run_enum(int nthreads) {
    NTASK = 0; next_task = 0;
    TASKS[NTASK++] = (task_t){0, 0};
    for (int k1 = N; k1 >= 2; k1--) {
        TASKS[NTASK++] = (task_t){k1, 0};
        int mx = N - k1 < k1 ? N - k1 : k1;
        for (int k2 = mx; k2 >= 2; k2--) TASKS[NTASK++] = (task_t){k1, k2};
    }
    // big tasks first: small k1 around sqrt(N) are the heavy ones; order by estimated size is not needed with 3 threads
    pthread_t th[NT];
    for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker, (void *)(long)i);
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
}

// ---------- leaf actions ----------
static uint64_t total[NT];
static pthread_mutex_t omtx = PTHREAD_MUTEX_INITIALIZER;
static inline uint64_t red_index(const int *S, int *ok) {
    uint64_t idx = 0;
    for (int j = 0; j < KD; j++) idx += (uint64_t)md(S[KEEP[j]], 5) * pw5[j];
    *ok = 1;
    for (int d = 0; d < ND; d++) {
        long v = DCONST[d];
        for (int i = 0; i < 15; i++) v += (long)DCOEF[d][i] * S[i];
        if (md(v - S[DROP[d]], 5)) *ok = 0;
    }
    return idx;
}
static uint64_t LIFT_RELFAIL[NT];
static int NB, A0B[8][15];
static void leaf(int tid, const int *S) {
    total[tid]++;
    if (MODE == 0) {
        pthread_mutex_lock(&omtx);
        for (int i = 0; i < 15; i++) printf(i ? " %d" : "%d", S[i]);
        printf("\n");
        pthread_mutex_unlock(&omtx);
    } else if (MODE == 1) {
        int ok; uint64_t idx = red_index(S, &ok);
        if (!ok) __atomic_fetch_add(&relfail, 1, __ATOMIC_RELAXED);
        __atomic_fetch_add(&H[idx], 1, __ATOMIC_RELAXED);
    } else if (MODE == 2) {
        uint64_t *C = CNTT[tid];
        for (int a = 0; a < NA; a++) {
            long v = 0; for (int i = 0; i < 15; i++) v += (long)AV[a][i] * S[i];
            C[a * AM + md(v, AM)]++;
        }
    } else if (MODE == 3) {
        int ok; uint64_t idx = red_index(S, &ok);
        if (!ok) LIFT_RELFAIL[tid]++;
        for (int b = 0; b < NB; b++) {
            long v = 0; for (int i = 0; i < 15; i++) v += (long)A0B[b][i] * S[i];
            int t = md(v, 25) / 5;
            cell_t *p = &H[idx * NB + b], old = __atomic_load_n(p, __ATOMIC_RELAXED), nw;
            do { uint32_t s2 = (uint32_t)old + ZQ[t]; if (s2 >= Q) s2 -= Q; nw = (cell_t)s2; } while (!__atomic_compare_exchange_n(p, &old, nw, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
        }
    }
}

// ---------- DFT mod Q over F_5^KD ----------
static uint64_t LEN;
static cell_t *FA; static uint64_t FSTRIDE;
typedef struct { uint64_t g0, g1; } rng_t;
static void *fft_pass(void *arg) {
    rng_t *rg = arg; uint64_t s = FSTRIDE;
    for (uint64_t g = rg->g0; g < rg->g1; g++) {
        uint64_t hi = g / s, lo = g % s, base = hi * 5 * s + lo;
        uint64_t x[5], y[5];
        for (int j = 0; j < 5; j++) x[j] = FA[base + j * s];
        for (int k = 0; k < 5; k++) {
            uint64_t acc = 0;
            for (int j = 0; j < 5; j++) acc += x[j] * ZQ[(j * k) % 5] % Q;
            y[k] = acc % Q;
        }
        for (int k = 0; k < 5; k++) FA[base + k * s] = (cell_t)y[k];
    }
    return NULL;
}
static void dft(cell_t *A, int dims, uint64_t base) {
    FA = A; uint64_t len = base * pw5[dims], ng = len / 5;
    for (int d = 0; d < dims; d++) {
        FSTRIDE = base * pw5[d];
        pthread_t th[NT]; rng_t rg[NT];
        for (int i = 0; i < NT; i++) { rg[i].g0 = ng * i / NT; rg[i].g1 = ng * (i + 1) / NT; pthread_create(&th[i], NULL, fft_pass, &rg[i]); }
        for (int i = 0; i < NT; i++) pthread_join(th[i], NULL);
    }
}
static void setup_q(uint32_t q) {
    Q = q; uint64_t z = 1, g;
    for (g = 2;; g++) { // z = g^((q-1)/5)
        uint64_t e = (q - 1) / 5, b = g % q; z = 1;
        while (e) { if (e & 1) z = z * b % q; b = b * b % q; e >>= 1; }
        if (z != 1) break;
    }
    ZQ[0] = 1; for (int i = 1; i < 5; i++) ZQ[i] = (uint32_t)((uint64_t)ZQ[i - 1] * z % q);
}

int main(int argc, char **argv) {
    pw5[0] = 1; for (int i = 1; i < 20; i++) pw5[i] = pw5[i - 1] * 5;
    build_core_table();
    const char *m = argv[1]; N = atoi(argv[2]);
    if (!strcmp(m, "dump")) { MODE = 0; run_enum(1); return 0; }
    if (!strcmp(m, "fft5")) {
        MODE = 1; read_rel(argv[3]); setup_q((uint32_t)strtoul(argv[4], 0, 10));
        LEN = pw5[KD]; H = calloc(LEN, sizeof(cell_t)); if (!H) { perror("calloc"); return 1; }
        run_enum(NT);
        uint64_t tot = 0; for (int i = 0; i < NT; i++) tot += total[i];
        uint64_t hs = 0, nz = 0; for (uint64_t i = 0; i < LEN; i++) { hs += H[i]; if (H[i]) nz++; }
        fprintf(stderr, "partitions %llu histsum %llu nonzero_cells %llu relfail %llu\n", (unsigned long long)tot,
                (unsigned long long)hs, (unsigned long long)nz, (unsigned long long)relfail);
        if (argc > 6) { FILE *hf = fopen(argv[6], "wb"); fwrite(H, sizeof(cell_t), LEN, hf); fclose(hf); }
        for (uint64_t i = 0; i < LEN; i++) H[i] %= Q;
        dft(H, KD, 1);
        FILE *o = fopen(argv[5], "w"); uint64_t zc = 0;
        for (uint64_t i = 0; i < LEN; i++) if (H[i] == 0) {
            zc++; fprintf(o, "%llu", (unsigned long long)i);
            for (int j = 0; j < KD; j++) fprintf(o, " %d", (int)((i / pw5[j]) % 5));
            fprintf(o, "\n");
        }
        fclose(o);
        fprintf(stderr, "zeros %llu (F(0)=%u)\n", (unsigned long long)zc, H[0]);
        return 0;
    }
    if (!strcmp(m, "count")) {
        MODE = 2; AM = atoi(argv[3]);
        FILE *f = fopen(argv[4], "r"); NA = 0;
        while (NA < 2000 && fscanf(f, "%d", &AV[NA][0]) == 1) { for (int i = 1; i < 15; i++) if (fscanf(f, "%d", &AV[NA][i]) != 1) return 1; NA++; }
        fclose(f);
        for (int t = 0; t < NT; t++) CNTT[t] = calloc((size_t)NA * AM, 8);
        run_enum(NT);
        uint64_t tot = 0; for (int i = 0; i < NT; i++) tot += total[i];
        printf("# partitions %llu\n", (unsigned long long)tot);
        for (int a = 0; a < NA; a++) {
            for (int i = 0; i < 15; i++) printf("%d ", AV[a][i]);
            printf("|");
            for (int j = 0; j < AM; j++) { uint64_t c = 0; for (int t = 0; t < NT; t++) c += CNTT[t][a * AM + j]; printf(" %llu", (unsigned long long)c); }
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(m, "lift")) {
        // argv: lift n relfile a0file q outfile batch
        // For a0 (integer lift of a mod-5 vector) and u in F_5^15: a = a0 + 5u mod 25.
        // G(v) = sum_{lambda -> v} zeta5^{t(lambda)}, t = floor((a0.S mod 25)/5), v = reduced S mod 5.
        // F(a0+5u) = 0  <=>  Ghat(u' + k a0') = 0 for k = 0..4 (u' = reduction of u, a0' = reduction of a0).
        MODE = 3; read_rel(argv[3]); setup_q((uint32_t)strtoul(argv[5], 0, 10));
        int batch = atoi(argv[7]);
        FILE *f = fopen(argv[4], "r"); int na = 0; static int A0S[2000][15];
        while (na < 2000 && fscanf(f, "%d", &A0S[na][0]) == 1) { for (int i = 1; i < 15; i++) if (fscanf(f, "%d", &A0S[na][i]) != 1) return 1; na++; }
        fclose(f);
        FILE *o = fopen(argv[6], "w");
        uint64_t L = pw5[KD]; H = malloc((size_t)batch * L * sizeof(cell_t));
        uint64_t *zl = malloc(sizeof(uint64_t) * 20000000);
        for (int a = 0; a < na; a += batch) {
            NB = na - a < batch ? na - a : batch;
            for (int b = 0; b < NB; b++) memcpy(A0B[b], A0S[a + b], sizeof A0B[b]);
            memset(H, 0, (size_t)NB * L * sizeof(cell_t));
            run_enum(NT);
            uint64_t tot = 0, rf = 0; for (int i = 0; i < NT; i++) { tot += total[i]; total[i] = 0; rf += LIFT_RELFAIL[i]; LIFT_RELFAIL[i] = 0; }
            dft(H, KD, NB);
            if (getenv("PROBE")) {
                FILE *pf = fopen(getenv("PROBE"), "r"), *po = fopen("probe_out.txt", a ? "a" : "w"); unsigned long long pu;
                while (fscanf(pf, "%llu", &pu) == 1) for (int b = 0; b < NB; b++) fprintf(po, "%d %llu %u\n", a + b, pu, (unsigned)H[pu * NB + b]);
                fclose(pf); fclose(po);
            }
            for (int b = 0; b < NB; b++) {
                int ap[15] = {0};
                for (int j = 0; j < KD; j++) ap[j] = A0B[b][KEEP[j]];
                for (int d = 0; d < ND; d++) for (int j = 0; j < KD; j++) ap[j] += A0B[b][DROP[d]] * DCOEF[d][KEEP[j]];
                for (int j = 0; j < KD; j++) ap[j] = md(ap[j], 5);
                uint64_t nz = 0, nal = 0, over = 0;
                for (uint64_t u = 0; u < L; u++) if (H[u * NB + b] == 0) { if (nz < 20000000) zl[nz] = u; else over = 1; nz++; }
                fprintf(o, "a0 ");
                for (int i = 0; i < 15; i++) fprintf(o, "%d ", A0B[b][i]);
                fprintf(o, "| a0red ");
                for (int j = 0; j < KD; j++) fprintf(o, "%d", ap[j]);
                fprintf(o, " | parts %llu relfail %llu | Ghat(0)=%u zeros %llu%s | alive:", (unsigned long long)tot,
                        (unsigned long long)rf, (unsigned)H[b], (unsigned long long)nz, over ? " OVERFLOW" : "");
                uint64_t lim = nz < 20000000 ? nz : 20000000;
                for (uint64_t z = 0; z < lim; z++) {
                    uint64_t u = zl[z]; int all = 1;
                    for (int k = 1; k < 5 && all; k++) {
                        uint64_t w = 0;
                        for (int j = 0; j < KD; j++) w += (uint64_t)(((u / pw5[j]) % 5 + k * ap[j]) % 5) * pw5[j];
                        if (H[w * NB + b] != 0) all = 0;
                    }
                    if (all) { nal++; if (nal <= 5000) fprintf(o, " %llu", (unsigned long long)u); }
                }
                fprintf(o, " | alive_count %llu\n", (unsigned long long)nal);
            }
            fflush(o);
            fprintf(stderr, "batch at %d done\n", a);
        }
        fclose(o);
        return 0;
    }
    return 1;
}
