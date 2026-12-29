/* Independent verification of the C125 reduction on actual elements.
   Usage: a0b K   (N=5K+4, M=K)
   Elements of A0: (kappa', Q); kappa' is a passive coordinate (the action touches only Q),
   so Q-level objects are enumerated and weighted by the number of 5-cores of size N-|Q|;
   on R1 the core enters L via Q(c(kappa')), tallied over the actual cores of that size. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define NMAX 24
#define MAXP 9000
#define HSZ (1<<16)

static int K, N, M;
static int np_ = 0;
static unsigned char mult[MAXP][NMAX + 1];
static int psize[MAXP], plen[MAXP], lexrank[MAXP];
static int parts[MAXP][NMAX + 1];
static int bysize_start[NMAX + 2];
static int htab[HSZ];
static int chg[MAXP][NMAX + 1][NMAX + 1];

/* cores */
static long long ncore[256];
static long long qcore[256][5];
typedef struct { int n[5]; int size; } core_t;
static core_t *cores; static int ncores = 0;

static int mod5(long long x) { int r = (int)(x % 5); return r < 0 ? r + 5 : r; }
static int inv5(int a) { for (int x = 1; x < 5; x++) if ((a * x) % 5 == 1) return x; return 0; }

static uint32_t hkey(const unsigned char *m) { uint32_t h = 2166136261u; for (int s = 0; s <= NMAX; s++) { h ^= m[s]; h *= 16777619u; } return h; }
static void hins(int idx) { uint32_t h = hkey(mult[idx]) & (HSZ - 1); while (htab[h] >= 0) h = (h + 1) & (HSZ - 1); htab[h] = idx; }
static int hfind(const unsigned char *m) { uint32_t h = hkey(m) & (HSZ - 1); while (htab[h] >= 0) { if (!memcmp(mult[htab[h]], m, NMAX + 1)) return htab[h]; h = (h + 1) & (HSZ - 1); } return -1; }

static int cur[NMAX + 1];
static void genp(int n, int rem, int maxp, int len) {
    if (rem == 0) { int i = np_++; psize[i] = n; plen[i] = len; memset(mult[i], 0, NMAX + 1);
        for (int j = 0; j < len; j++) { parts[i][j] = cur[j]; mult[i][cur[j]]++; } return; }
    for (int p = (maxp < rem ? maxp : rem); p >= 1; p--) { cur[len] = p; genp(n, rem - p, p, len + 1); }
}
static int lexcmp(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    for (int j = 0;; j++) { if (j >= plen[x] && j >= plen[y]) return 0; if (j >= plen[x]) return -1; if (j >= plen[y]) return 1;
        if (parts[x][j] != parts[y][j]) return parts[x][j] < parts[y][j] ? -1 : 1; }
}
/* charges of the 5-core of a partition by the abacus with 5*ceil(l/5) beads */
static void charges(int idx, int *n) {
    int l = plen[idx], B = 5 * ((l + 4) / 5); int cnt[5] = {0};
    for (int j = 1; j <= B; j++) { int part = j <= l ? parts[idx][j - 1] : 0; cnt[(part - j + B) % 5]++; }
    for (int i = 0; i < 5; i++) n[i] = cnt[i] - B / 5;
}
static int Qform(const int *x) { long long s = 0; for (int i = 0; i < 5; i++) s += (long long)i * i * x[i]; return mod5(s); }

/* lexicographic compare of 5-tuples */
static int tcmp(const int *a, const int *b) { for (int i = 0; i < 5; i++) if (lexrank[a[i]] != lexrank[b[i]]) return lexrank[a[i]] < lexrank[b[i]] ? -1 : 1; return 0; }

/* sigma on A0 */
static long long bad_sigma = 0;
static void sigma(const int *q, int s0, int m, int *out) {
    int v[5], qq[5];
    for (int i = 0; i < 5; i++) v[i] = mult[q[i]][s0];
    for (int i = 0; i < 5; i++) { int c = chg[q[i]][s0][v[(i + 4) % 5]]; if (c < 0) { bad_sigma++; c = q[i]; } qq[i] = c; }
    long long W = 0; for (int i = 0; i < 5; i++) W += (long long)i * psize[qq[i]];
    int r = mod5(-mod5(W) * inv5(mod5(m)));
    for (int i = 0; i < 5; i++) out[i] = qq[mod5(i - r)];
}

/* tallies */
static long long Acnt_b[5];                /* |A_b| via size vectors (count) */
static long long A0_elems = 0, A0_Q = 0;
static long long free_elems = 0, free_Q = 0, R1_elems = 0, R1_Q = 0;
static long long free_pos[5], R1_L[5], Bnc_t[5], Bc_f[5];
static long long orbit_fail = 0, fixedpts = 0, leaveA0 = 0, pi_changed = 0, size_changed = 0, s0_changed = 0, pos_noncover = 0;
static long long B_elems = 0, Bnc_elems = 0, Bc_elems = 0, B_fixed = 0, Brot_fail = 0;
static long long R1_bad = 0;
static long long R1_by_nu_k[NMAX + 1][NMAX + 1];

static int fval(const int *c, const int *d) {
    int r = mod5(M);
    long long v;
    if (r == 2) v = -2LL * c[2] - 2LL * c[3] - c[4] + 2LL * d[1] - 2LL * d[4] + 1;
    else if (r == 3) v = -2LL * c[2] + 2LL * c[4] + d[1] + 2LL * d[2] + 2LL * d[3];
    else if (r == 4) v = (long long)c[2] + c[3] - 2LL * c[4] - 2LL * d[1] + d[2] + d[3];
    else return -1;
    return mod5(v);
}

static void process_A0(const int *q, int m) {
    long long w = ncore[N - m];
    A0_Q++; A0_elems += w;
    /* T, pi */
    int nonconst = 0, s0 = -1, nu = -1;
    int pimin[NMAX + 1];
    for (int s = 1; s <= m && s <= NMAX; s++) {
        int mn = 99, mx = -1;
        for (int i = 0; i < 5; i++) { int a = mult[q[i]][s]; if (a < mn) mn = a; if (a > mx) mx = a; }
        pimin[s] = mn;
        if (mx > mn) { nonconst++; if (s0 < 0) s0 = s; nu = s; }
    }
    if (nonconst >= 2) {
        free_Q++; free_elems += w;
        int orb[6][5]; memcpy(orb[0], q, sizeof(int) * 5);
        for (int j = 1; j <= 5; j++) sigma(orb[j - 1], s0, m, orb[j]);
        if (tcmp(orb[5], orb[0]) != 0) orbit_fail++;
        for (int j = 1; j <= 4; j++) if (tcmp(orb[j], orb[0]) == 0) fixedpts++;
        for (int j = 0; j < 5; j++) for (int jj = j + 1; jj < 5; jj++) if (tcmp(orb[j], orb[jj]) == 0) orbit_fail++;
        for (int j = 1; j <= 5; j++) {
            long long W = 0, sz = 0; for (int i = 0; i < 5; i++) { W += (long long)i * psize[orb[j][i]]; sz += psize[orb[j][i]]; }
            if (mod5(W) != 0) leaveA0++;
            if (sz != m) size_changed++;
            int nc2 = 0, s02 = -1;
            for (int s = 1; s <= m; s++) { int mn = 99, mx = -1; for (int i = 0; i < 5; i++) { int a = mult[orb[j][i]][s]; if (a < mn) mn = a; if (a > mx) mx = a; }
                if (mn != pimin[s]) pi_changed++; if (mx > mn) { nc2++; if (s02 < 0) s02 = s; } }
            if (nc2 != nonconst || s02 != s0) s0_changed++;
        }
        /* position: t = -r where sigma^r(x) is lex min */
        int r = 0; for (int j = 1; j < 5; j++) if (tcmp(orb[j], orb[r]) < 0) r = j;
        int t = mod5(-r);
        free_pos[t] += w;
    } else if (nonconst == 1) {
        R1_Q++; R1_elems += w;
        int v[5], k = 0; long long wi = 0;
        for (int i = 0; i < 5; i++) { v[i] = mult[q[i]][nu] - pimin[nu]; k += v[i]; wi += (long long)i * v[i]; }
        if (nu % 5 == 0 || k % 5 == 0 || mod5(wi) != 0) R1_bad++;
        R1_by_nu_k[nu][k] += w;
        int qm = Qform(v);
        for (int a = 0; a < 5; a++) R1_L[(a + qm) % 5] += qcore[N - m][a];
    } else R1_bad++; /* T empty impossible */
}

static void process_B(const int *q, int m) {
    int j = m / 5; long long w = ncore[M - j];
    B_elems += w;
    int cst = 1; for (int i = 1; i < 5; i++) if (q[i] != q[0]) cst = 0;
    if (!cst) {
        Bnc_elems += w;
        int rot[5][5]; int seen = 0;
        for (int r = 0; r < 5; r++) for (int i = 0; i < 5; i++) rot[r][i] = q[mod5(i - r)];
        for (int r = 1; r < 5; r++) if (tcmp(rot[r], rot[0]) == 0) B_fixed++;
        for (int r = 0; r < 5; r++) {
            int best = 0; for (int i = 1; i < 5; i++) if (lexrank[rot[r][i]] < lexrank[rot[r][best]]) best = i;
            int kk = 0, si = 0; for (int i = 0; i < 5; i++) if (rot[r][i] == rot[r][best]) { kk++; si += i; }
            int t = mod5(inv5(kk) * si);
            seen |= 1 << t;
            if (r == 0) Bnc_t[t] += w;
        }
        if (seen != 31) Brot_fail++;
    } else {
        int R = q[0]; int d[5]; charges(R, d);
        int s = M - psize[R];
        for (int c = 0; c < ncores; c++) if (cores[c].size == s) { Bc_elems++; int fv = fval(cores[c].n, d); if (fv < 0) { fprintf(stderr, "f undef\n"); exit(1); } Bc_f[fv]++; }
    }
}

/* recursive tuple enumeration with total size <= maxtot; at leaf call cb */
static int tq[5], tsz[5];
static void enumA0(int i, int used, long long W) {
    if (i == 4) {
        /* need 4*a4 + W == 0 mod 5 -> a4 == W mod 5 (4 = -1) */
        int need = mod5(W);
        for (int a = need; a <= N - used; a += 5) {
            int m = used + a; if (m % 5 == 0) continue;
            for (int p = bysize_start[a]; p < bysize_start[a + 1]; p++) { tq[4] = p; process_A0(tq, m); }
        }
        return;
    }
    for (int a = 0; a <= N - used; a++)
        for (int p = bysize_start[a]; p < bysize_start[a + 1]; p++) { tq[i] = p; enumA0(i + 1, used + a, W + (long long)i * a); }
}
static void enumB(int i, int used) {
    if (i == 4) {
        for (int a = 0; a <= 5 * M - used; a++) { int m = used + a; if (m % 5) continue;
            for (int p = bysize_start[a]; p < bysize_start[a + 1]; p++) { tq[4] = p; process_B(tq, m); } }
        return;
    }
    for (int a = 0; a <= 5 * M - used; a++)
        for (int p = bysize_start[a]; p < bysize_start[a + 1]; p++) { tq[i] = p; enumB(i + 1, used + a); }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]); N = 5 * K + 4; M = K;
    if (N > NMAX || 5 * M > NMAX) { fprintf(stderr, "NMAX\n"); return 1; }
    for (int n = 0; n <= NMAX; n++) { bysize_start[n] = np_; genp(n, n, n, 0); }
    bysize_start[NMAX + 1] = np_;
    int *ord = malloc(sizeof(int) * np_); for (int i = 0; i < np_; i++) ord[i] = i;
    qsort(ord, np_, sizeof(int), lexcmp); for (int i = 0; i < np_; i++) lexrank[ord[i]] = i;
    memset(htab, -1, sizeof htab); for (int i = 0; i < np_; i++) hins(i);
    unsigned char tmp[NMAX + 1];
    for (int i = 0; i < np_; i++) for (int s = 0; s <= NMAX; s++) for (int c = 0; c <= NMAX; c++) {
        memcpy(tmp, mult[i], NMAX + 1);
        if (s == 0) { chg[i][s][c] = -1; continue; }
        int newsize = psize[i] - s * tmp[s] + s * c;
        if (newsize > NMAX) { chg[i][s][c] = -1; continue; }
        tmp[s] = c; chg[i][s][c] = hfind(tmp);
    }
    /* cores by charge vectors */
    cores = malloc(sizeof(core_t) * 2000000);
    int Bx = 8;
    for (int a = -Bx; a <= Bx; a++) for (int b = -Bx; b <= Bx; b++) for (int c = -Bx; c <= Bx; c++) for (int d = -Bx; d <= Bx; d++) {
        int n[5] = {-(a + b + c + d), a, b, c, d};
        long long sq = 0, lin = 0; for (int i = 0; i < 5; i++) { sq += (long long)n[i] * n[i]; lin += (long long)i * n[i]; }
        long long sz = 5 * sq / 2 + lin;
        if (sz <= NMAX) { core_t *C = &cores[ncores++]; memcpy(C->n, n, sizeof n); C->size = (int)sz; ncore[sz]++; qcore[sz][Qform(n)]++; }
    }
    /* cross-check: cores from actual partitions (5-core = no 5-hook, via abacus: partition is a core iff charges give its size) */
    long long ncore_part[NMAX + 1] = {0}; long long qcore_part[NMAX + 1][5]; memset(qcore_part, 0, sizeof qcore_part);
    for (int i = 0; i < np_; i++) { int n[5]; charges(i, n); long long sq = 0, lin = 0;
        for (int t = 0; t < 5; t++) { sq += (long long)n[t] * n[t]; lin += (long long)t * n[t]; }
        if (5 * sq / 2 + lin == psize[i]) { ncore_part[psize[i]]++; qcore_part[psize[i]][Qform(n)]++; } }
    int coremis = 0; for (int s = 0; s <= NMAX; s++) { if (ncore_part[s] != ncore[s]) coremis++; for (int a = 0; a < 5; a++) if (qcore_part[s][a] != qcore[s][a]) coremis++; }
    printf("K=%d N=%d M=%d partitions<=%d: %d ; core tables (charge box vs actual partitions) mismatches: %d\n", K, N, M, NMAX, np_, coremis);
    /* |A_b| by size vectors */
    long long pc[NMAX + 1]; for (int n = 0; n <= NMAX; n++) pc[n] = bysize_start[n + 1] - bysize_start[n];
    for (int a0 = 0; a0 <= N; a0++) for (int a1 = 0; a0 + a1 <= N; a1++) for (int a2 = 0; a0 + a1 + a2 <= N; a2++)
        for (int a3 = 0; a0 + a1 + a2 + a3 <= N; a3++) for (int a4 = 0; a0 + a1 + a2 + a3 + a4 <= N; a4++) {
            int m = a0 + a1 + a2 + a3 + a4; if (m % 5 == 0) continue;
            int b = mod5(a1 + 2 * a2 + 3 * a3 + 4 * a4);
            Acnt_b[b] += pc[a0] * pc[a1] * pc[a2] * pc[a3] * pc[a4] * ncore[N - m];
        }
    enumA0(0, 0, 0);
    enumB(0, 0);
    printf("|A_b| b=0..4: %lld %lld %lld %lld %lld\n", Acnt_b[0], Acnt_b[1], Acnt_b[2], Acnt_b[3], Acnt_b[4]);
    printf("A0 enumerated: elements %lld (Q-tuples %lld)\n", A0_elems, A0_Q);
    printf("B enumerated: elements %lld (nonconst %lld, const %lld)\n", B_elems, Bnc_elems, Bc_elems);
    printf("|A0|+|B| = %lld\n", A0_elems + B_elems);
    printf("free part: elements %lld (Q %lld); R1: elements %lld (Q %lld); R1 malformed %lld\n", free_elems, free_Q, R1_elems, R1_Q, R1_bad);
    printf("sigma: chg-failures %lld, sigma^5!=id or repeated in orbit %lld, fixed points %lld, leaves A0 %lld, |Q| changed %lld, pi changed %lld, smallest size/#sizes changed %lld\n",
           bad_sigma, orbit_fail, fixedpts, leaveA0, size_changed, pi_changed, s0_changed);
    printf("free part orbit position classes: %lld %lld %lld %lld %lld\n", free_pos[0], free_pos[1], free_pos[2], free_pos[3], free_pos[4]);
    printf("R1 L classes: %lld %lld %lld %lld %lld\n", R1_L[0], R1_L[1], R1_L[2], R1_L[3], R1_L[4]);
    printf("R1 by (nu,k) [elements]:"); for (int nu = 1; nu <= N; nu++) for (int k = 1; k <= N; k++) if (R1_by_nu_k[nu][k]) printf(" (%d,%d):%lld", nu, k, R1_by_nu_k[nu][k]); printf("\n");
    printf("B nonconst: rotation fixed points %lld, orbits without all 5 stat values %lld, stat classes: %lld %lld %lld %lld %lld\n",
           B_fixed, Brot_fail, Bnc_t[0], Bnc_t[1], Bnc_t[2], Bnc_t[3], Bnc_t[4]);
    printf("B const: f classes: %lld %lld %lld %lld %lld\n", Bc_f[0], Bc_f[1], Bc_f[2], Bc_f[3], Bc_f[4]);
    long long tot[5]; for (int a = 0; a < 5; a++) tot[a] = free_pos[a] + R1_L[a] + Bnc_t[a] + Bc_f[a];
    printf("D(a) assembled on A0 u B: %lld %lld %lld %lld %lld (sum %lld)\n", tot[0], tot[1], tot[2], tot[3], tot[4], tot[0] + tot[1] + tot[2] + tot[3] + tot[4]);
    return 0;
}
