#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 64
#define MAXFILL 64
#define NTHREADS_MAX 8
#define SPLIT 18

static int T, Z, N, K, NTHREADS;

typedef struct {
    int nw;
    unsigned char w[MAXFILL][16];
    int len[MAXFILL];
} fillset_t;

static fillset_t FILL_BLOCK, FILL_SEG;

typedef struct {
    int a, b, is_block;
} piece_t;

typedef struct {
    uint64_t cells, words_leaf, words_fill, ordered, nonordered;
    uint64_t over_m, f_empty, bad_cover, member_mismatch, v_over_m;
    uint64_t best_ord, best_m;
    uint64_t classes[16];
    uint64_t ord_res[16];
} acc_t;

typedef struct {
    int len;
    unsigned char w[MAXN];
} prefix_t;

static prefix_t *TASKS;
static int NTASKS, CAP_TASKS;
static atomic_int NEXT_TASK;

static void gen_fill(fillset_t *fs, int s, unsigned char *cur, int len, int p) {
    if (p == s) {
        memcpy(fs->w[fs->nw], cur, len);
        fs->len[fs->nw] = len;
        fs->nw++;
        return;
    }
    for (int v = 1; v <= 2; v++)
        if (p + v <= s) {
            cur[len] = v;
            gen_fill(fs, s, cur, len + 1, p + v);
        }
}

static uint64_t cutmask(const unsigned char *w, int len) {
    uint64_t m = 1;
    int p = 0;
    for (int i = 0; i < len; i++) {
        p += w[i];
        m |= 1ULL << p;
    }
    return m;
}

#define BIT(m, c) (((m) >> (c)) & 1ULL)

static int structure(uint64_t m, int *L, int *R, piece_t *pc) {
    int l = -1, r = -1;
    for (int j = 0; j <= K; j++)
        if (BIT(m, Z * j) && BIT(m, Z * j + Z - 1)) {
            if (l < 0) l = j;
            r = j;
        }
    if (l < 0) return -1;
    *L = l;
    *R = r;
    int np = 0;
    if (l == r) {
        if (l >= 1) pc[np++] = (piece_t){Z * (l - 1) + 1, Z * (l - 1) + Z - 2, 0};
        pc[np++] = (piece_t){Z * l + 1, Z * l + Z - 1, 1};
        for (int d = 1; d <= 2; d++)
            if (l + d <= K) pc[np++] = (piece_t){Z * (l + d) + 2, Z * (l + d) + Z - 1, 0};
    } else {
        pc[np++] = (piece_t){Z * l + 1, Z * l + Z - 1, 1};
        pc[np++] = (piece_t){Z * r + 1, Z * r + Z - 1, 1};
    }
    return np;
}

static int ordered_crank(const unsigned char *w, int len, int *crank) {
    int i = 0, a = 0;
    while (i < len && w[i] == 1) {
        a++;
        i++;
    }
    int prev = -1, last = -1, mu = 0;
    while (i < len) {
        i++;
        int k = 0;
        while (i < len && w[i] == 1) {
            k++;
            i++;
        }
        if (k < prev) return 0;
        prev = k;
        last = k;
        if (k + 2 > a) mu++;
    }
    int c = (a == 0) ? last + 2 : mu - a;
    c %= T;
    if (c < 0) c += T;
    *crank = c;
    return 1;
}

static void process_cell(const unsigned char *rep, int rlen, int L, int R, const piece_t *pc, int np, acc_t *acc) {
    /* split rep into context parts and piece slots */
    unsigned char ctx[8][MAXN];
    int ctxlen[8];
    int slot = 0;
    memset(ctxlen, 0, sizeof ctxlen);
    int p = 0;
    for (int i = 0; i < rlen; i++) {
        int start = p + 1;
        p += rep[i];
        if (slot < np && start >= pc[slot].a && p <= pc[slot].b) {
            if (p == pc[slot].b) slot++;
            continue;
        }
        ctx[slot][ctxlen[slot]++] = rep[i];
    }
    const fillset_t *fs[4];
    uint64_t size = 1;
    for (int k = 0; k < np; k++) {
        fs[k] = pc[k].is_block ? &FILL_BLOCK : &FILL_SEG;
        size *= fs[k]->nw;
    }
    uint64_t m = size / T;
    if (size % T) acc->member_mismatch++;
    uint64_t V[16] = {0}, nord = 0;
    int idx[4] = {0, 0, 0, 0};
    unsigned char w[MAXN];
    for (;;) {
        int len = 0;
        for (int k = 0; k < np; k++) {
            memcpy(w + len, ctx[k], ctxlen[k]);
            len += ctxlen[k];
            memcpy(w + len, fs[k]->w[idx[k]], fs[k]->len[idx[k]]);
            len += fs[k]->len[idx[k]];
        }
        memcpy(w + len, ctx[np], ctxlen[np]);
        len += ctxlen[np];
        uint64_t cm = cutmask(w, len);
        int L2, R2;
        piece_t pc2[4];
        int np2 = structure(cm, &L2, &R2, pc2);
        if (np2 != np || L2 != L || R2 != R || memcmp(pc2, pc, np * sizeof(piece_t)) != 0) acc->member_mismatch++;
        acc->words_fill++;
        int cr;
        if (ordered_crank(w, len, &cr)) {
            V[cr]++;
            nord++;
        }
        int k = np - 1;
        while (k >= 0) {
            idx[k]++;
            if (idx[k] < fs[k]->nw) break;
            idx[k] = 0;
            k--;
        }
        if (k < 0) break;
    }
    acc->cells++;
    acc->ordered += nord;
    acc->nonordered += size - nord;
    if (nord > m) acc->over_m++;
    if (nord * acc->best_m > acc->best_ord * m) {
        acc->best_ord = nord;
        acc->best_m = m;
    }
    for (int r = 0; r < T; r++) {
        acc->ord_res[r] += V[r];
        if (V[r] > m)
            acc->v_over_m++;
        else
            acc->classes[r] += m - V[r];
    }
}

static void leaf(const unsigned char *w, int len, acc_t *acc) {
    acc->words_leaf++;
    uint64_t cm = cutmask(w, len);
    int L, R;
    piece_t pc[4];
    int np = structure(cm, &L, &R, pc);
    if (np < 0) {
        acc->f_empty++;
        return;
    }
    int rep = 1;
    for (int k = 0; k < np; k++) {
        if (!BIT(cm, pc[k].a - 1) || !BIT(cm, pc[k].b)) {
            acc->bad_cover++;
            return;
        }
        for (int c = pc[k].a; c < pc[k].b; c++)
            if (!BIT(cm, c)) rep = 0;
    }
    if (rep) process_cell(w, len, L, R, pc, np, acc);
}

static void dfs(unsigned char *w, int len, int p, acc_t *acc) {
    if (p == N) {
        leaf(w, len, acc);
        return;
    }
    w[len] = 1;
    dfs(w, len + 1, p + 1, acc);
    if (p + 2 <= N) {
        w[len] = 2;
        dfs(w, len + 1, p + 2, acc);
    }
}

static void gen_tasks(unsigned char *w, int len, int p) {
    if (p >= SPLIT || p == N) {
        if (NTASKS == CAP_TASKS) {
            CAP_TASKS = CAP_TASKS ? 2 * CAP_TASKS : 1024;
            TASKS = realloc(TASKS, CAP_TASKS * sizeof(prefix_t));
        }
        TASKS[NTASKS].len = len;
        memcpy(TASKS[NTASKS].w, w, len);
        NTASKS++;
        return;
    }
    w[len] = 1;
    gen_tasks(w, len + 1, p + 1);
    if (p + 2 <= N) {
        w[len] = 2;
        gen_tasks(w, len + 1, p + 2);
    }
}

static void *worker(void *arg) {
    acc_t *acc = arg;
    for (;;) {
        int i = atomic_fetch_add(&NEXT_TASK, 1);
        if (i >= NTASKS) break;
        unsigned char w[MAXN];
        memcpy(w, TASKS[i].w, TASKS[i].len);
        int p = 0;
        for (int k = 0; k < TASKS[i].len; k++) p += w[k];
        dfs(w, TASKS[i].len, p, acc);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "uso: %s t n [thread]\n", argv[0]);
        return 2;
    }
    T = atoi(argv[1]);
    N = atoi(argv[2]);
    NTHREADS = argc > 3 ? atoi(argv[3]) : 8;
    if (NTHREADS < 1 || NTHREADS > NTHREADS_MAX) NTHREADS = 8;
    if (T == 7) Z = 8;
    else if (T == 11) Z = 10;
    else return 2;
    if ((N - (Z - 1)) % Z != 0 || N >= 63) return 2;
    K = (N - (Z - 1)) / Z;
    unsigned char cur[16];
    gen_fill(&FILL_BLOCK, Z - 1, cur, 0, 0);
    gen_fill(&FILL_SEG, Z - 2, cur, 0, 0);
    unsigned char w[MAXN];
    gen_tasks(w, 0, 0);
    pthread_t th[NTHREADS_MAX];
    acc_t acc[NTHREADS_MAX];
    memset(acc, 0, sizeof acc);
    for (int i = 0; i < NTHREADS; i++) {
        acc[i].best_m = 1;
        pthread_create(&th[i], NULL, worker, &acc[i]);
    }
    acc_t tot;
    memset(&tot, 0, sizeof tot);
    tot.best_m = 1;
    for (int i = 0; i < NTHREADS; i++) {
        pthread_join(th[i], NULL);
        acc_t *a = &acc[i];
        tot.cells += a->cells;
        tot.words_leaf += a->words_leaf;
        tot.words_fill += a->words_fill;
        tot.ordered += a->ordered;
        tot.nonordered += a->nonordered;
        tot.over_m += a->over_m;
        tot.f_empty += a->f_empty;
        tot.bad_cover += a->bad_cover;
        tot.member_mismatch += a->member_mismatch;
        tot.v_over_m += a->v_over_m;
        if (a->best_ord * tot.best_m > tot.best_ord * a->best_m) {
            tot.best_ord = a->best_ord;
            tot.best_m = a->best_m;
        }
        for (int r = 0; r < T; r++) {
            tot.classes[r] += a->classes[r];
            tot.ord_res[r] += a->ord_res[r];
        }
    }
    uint64_t fa = 1, fb = 1;
    for (int i = 0; i < N; i++) {
        uint64_t c = fa + fb;
        fa = fb;
        fb = c;
    }
    printf("t=%d n=%d K=%d thread=%d task=%d\n", T, N, K, NTHREADS, NTASKS);
    printf("F(n+1)=%llu parole_DFS=%llu somma_taglie_celle=%llu\n", (unsigned long long)fa,
           (unsigned long long)tot.words_leaf, (unsigned long long)tot.words_fill);
    printf("ordinate=%llu non_ordinate=%llu\n", (unsigned long long)tot.ordered, (unsigned long long)tot.nonordered);
    printf("celle=%llu max_ordinate/m=%llu/%llu (%.6f) celle_con_piu_di_m=%llu\n", (unsigned long long)tot.cells,
           (unsigned long long)tot.best_ord, (unsigned long long)tot.best_m, (double)tot.best_ord / tot.best_m,
           (unsigned long long)tot.over_m);
    printf("classi=[");
    uint64_t sc = 0;
    for (int r = 0; r < T; r++) {
        printf("%s%llu", r ? ", " : "", (unsigned long long)tot.classes[r]);
        sc += tot.classes[r];
    }
    printf("] somma=%llu\n", (unsigned long long)sc);
    printf("crank_ordinate_per_residuo=[");
    for (int r = 0; r < T; r++) printf("%s%llu", r ? ", " : "", (unsigned long long)tot.ord_res[r]);
    printf("]\n");
    printf("anomalie: F_vuoto=%llu pezzo_non_coperto=%llu membro_diverso=%llu residuo_oltre_m=%llu\n",
           (unsigned long long)tot.f_empty, (unsigned long long)tot.bad_cover,
           (unsigned long long)tot.member_mismatch, (unsigned long long)tot.v_over_m);
    return 0;
}
