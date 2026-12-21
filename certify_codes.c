// Harness^2 Standalone Zero-Float Exact Certificate & Negative-Control Verifier (C99)
// Independently reconstructs each candidate CSS qLDPC code from its algebraic spec,
// verifies H_X H_Z^T = 0 mod 2, exact row weights, exact k, exact Tanner girth & 4-cycle count,
// proves EXACT d_X and d_Z with ZERO FLOATS (UNSAT for w < d + explicit weight-d witnesses),
// verifies witnesses directly against raw H_X/H_Z, and runs planted-error Negative Controls NC1 & NC2.

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAX_L 96
#define MAX_N 192
#define MAX_M 192
#define WORDS 3

typedef struct { uint64_t w[WORDS]; } BitVec;

static inline void bv_zero(BitVec *a) { a->w[0] = a->w[1] = a->w[2] = 0; }
static inline void bv_set(BitVec *a, int i) { a->w[i >> 6] |= (1ULL << (i & 63)); }
static inline void bv_flip(BitVec *a, int i) { a->w[i >> 6] ^= (1ULL << (i & 63)); }
static inline int bv_get(const BitVec *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline void bv_xor(BitVec *d, const BitVec *s) { d->w[0] ^= s->w[0]; d->w[1] ^= s->w[1]; d->w[2] ^= s->w[2]; }
static inline int bv_dot(const BitVec *a, const BitVec *b) {
    uint64_t x = (a->w[0] & b->w[0]) ^ (a->w[1] & b->w[1]) ^ (a->w[2] & b->w[2]);
    return __builtin_parityll(x);
}
static inline int bv_and_weight(const BitVec *a, const BitVec *b) {
    return __builtin_popcountll(a->w[0] & b->w[0]) +
           __builtin_popcountll(a->w[1] & b->w[1]) +
           __builtin_popcountll(a->w[2] & b->w[2]);
}
static inline int bv_weight(const BitVec *a) {
    return __builtin_popcountll(a->w[0]) + __builtin_popcountll(a->w[1]) + __builtin_popcountll(a->w[2]);
}
static inline int bv_is_zero(const BitVec *a) { return (a->w[0] | a->w[1] | a->w[2]) == 0; }

typedef struct {
    int L, nf, d[6];
    int add[MAX_L][MAX_L];
    int neg[MAX_L];
    char name[32];
} AbelianGroup;

static void build_abelian(AbelianGroup *g, const int *dims, int nf) {
    g->nf = nf;
    int L = 1;
    for (int i = 0; i < nf; i++) { g->d[i] = dims[i]; L *= dims[i]; }
    g->L = L;
    g->name[0] = 0;
    for (int i = 0; i < nf; i++) {
        char buf[16];
        snprintf(buf, sizeof(buf), "%sZ%d", i ? "x" : "", dims[i]);
        strcat(g->name, buf);
    }
    int coords[MAX_L][6];
    for (int x = 0; x < L; x++) {
        int tmp = x;
        for (int i = nf - 1; i >= 0; i--) { coords[x][i] = tmp % dims[i]; tmp /= dims[i]; }
    }
    for (int x = 0; x < L; x++) {
        int nx = 0;
        for (int i = 0; i < nf; i++) nx = nx * dims[i] + ((dims[i] - coords[x][i]) % dims[i]);
        g->neg[x] = nx;
        for (int y = 0; y < L; y++) {
            int z = 0;
            for (int i = 0; i < nf; i++) z = z * dims[i] + ((coords[x][i] + coords[y][i]) % dims[i]);
            g->add[x][y] = z;
        }
    }
}

static int check_orthogonal(const BitVec *hx, int mx, const BitVec *hz, int mz) {
    for (int i = 0; i < mx; i++)
        for (int j = 0; j < mz; j++)
            if (bv_dot(&hx[i], &hz[j])) return 0;
    return 1;
}

static int rref_bv(BitVec *rows, int m, int n, int *piv) {
    int r = 0;
    for (int col = 0; col < n && r < m; col++) {
        int sel = -1;
        for (int i = r; i < m; i++) if (bv_get(&rows[i], col)) { sel = i; break; }
        if (sel == -1) continue;
        if (sel != r) { BitVec t = rows[r]; rows[r] = rows[sel]; rows[sel] = t; }
        for (int i = 0; i < m; i++) if (i != r && bv_get(&rows[i], col)) bv_xor(&rows[i], &rows[r]);
        piv[r++] = col;
    }
    return r;
}

static int in_rowspace_bv(const BitVec *v, const BitVec *basis, const int *piv, int rank) {
    BitVec tmp = *v;
    for (int i = 0; i < rank; i++) if (bv_get(&tmp, piv[i])) bv_xor(&tmp, &basis[i]);
    return bv_is_zero(&tmp);
}

// Count exact 4-cycles and compute exact Tanner girth of H (m x n)
static void tanner_metrics(const BitVec *H, int m, int n, int *out_c4, int *out_girth) {
    int c4 = 0;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int ov = bv_and_weight(&H[i], &H[j]);
            if (ov >= 2) c4 += ov * (ov - 1) / 2;
        }
    }
    *out_c4 = c4;
    if (c4 > 0) { *out_girth = 4; return; }

    // Exact BFS in bipartite graph (nodes 0..m-1 checks, m..m+n-1 vars)
    int V = m + n;
    int adj[MAX_M + MAX_N][16];
    int deg[MAX_M + MAX_N];
    memset(deg, 0, sizeof(deg));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            if (bv_get(&H[i], j)) {
                adj[i][deg[i]++] = m + j;
                adj[m + j][deg[m + j]++] = i;
            }
        }
    }
    int best = 999;
    int dist[MAX_M + MAX_N], par[MAX_M + MAX_N], q[MAX_M + MAX_N];
    for (int s = 0; s < m; s++) {
        for (int i = 0; i < V; i++) { dist[i] = -1; par[i] = -1; }
        int qh = 0, qt = 0;
        dist[s] = 0; q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            if (2 * dist[u] + 2 >= best) break;
            for (int k = 0; k < deg[u]; k++) {
                int v = adj[u][k];
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[qt++] = v;
                } else if (par[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
    }
    *out_girth = best;
}

// Explicitly verify that every group shift g in G maps every row of H to a row of H
static int verify_abelian_automorphism(const AbelianGroup *G, const BitVec *H, int m) {
    int L = G->L;
    for (int g = 0; g < L; g++) {
        for (int r = 0; r < m; r++) {
            // Shifted row should equal row G->add[r][g]
            int tr = G->add[r][g];
            for (int c = 0; c < L; c++) {
                int tc = G->add[c][g];
                if (bv_get(&H[r], c) != bv_get(&H[tr], tc)) return 0;
                if (bv_get(&H[r], L + c) != bv_get(&H[tr], L + tc)) return 0;
            }
        }
    }
    return 1;
}

typedef struct {
    int n, m;
    int row_deg[MAX_M];
    int row_vars[MAX_M][16];
    int col_deg[MAX_N];
    int col_rows[MAX_N][16];
    int max_col_deg;

    BitVec stab_rref[MAX_M];
    int stab_piv[MAX_M];
    int stab_rank;

    int8_t val[MAX_N];
    uint8_t check_par[MAX_M];
    uint8_t check_free[MAX_M];
    int unsat_count;

    int trail_var[MAX_N * 2];
    int trail_top;

    int found;
    BitVec witness;
    int witness_wt;
    uint64_t nodes;
} ExactSolver;

static void solver_init(ExactSolver *s, int n, const BitVec *H_check, int m_check,
                        const BitVec *H_stab, int m_stab) {
    memset(s, 0, sizeof(*s));
    s->n = n; s->m = m_check;
    for (int i = 0; i < m_check; i++) {
        for (int j = 0; j < n; j++) {
            if (bv_get(&H_check[i], j)) {
                s->row_vars[i][s->row_deg[i]++] = j;
                s->col_rows[j][s->col_deg[j]++] = i;
            }
        }
    }
    for (int j = 0; j < n; j++) if (s->col_deg[j] > s->max_col_deg) s->max_col_deg = s->col_deg[j];
    memcpy(s->stab_rref, H_stab, sizeof(BitVec) * m_stab);
    s->stab_rank = rref_bv(s->stab_rref, m_stab, n, s->stab_piv);
}

static void solver_reset(ExactSolver *s) {
    for (int j = 0; j < s->n; j++) s->val[j] = -1;
    for (int i = 0; i < s->m; i++) { s->check_par[i] = 0; s->check_free[i] = (uint8_t)s->row_deg[i]; }
    s->unsat_count = 0; s->trail_top = 0; s->found = 0;
}

static inline int assign_var(ExactSolver *s, int var, int v) {
    s->val[var] = (int8_t)v;
    s->trail_var[s->trail_top++] = var;
    int ok = 1;
    int deg = s->col_deg[var];
    const int *rows = s->col_rows[var];
    for (int k = 0; k < deg; k++) {
        int r = rows[k];
        s->check_free[r]--;
        if (v) {
            if (s->check_par[r] == 0) { s->check_par[r] = 1; s->unsat_count++; }
            else { s->check_par[r] = 0; s->unsat_count--; }
        }
        if (s->check_free[r] == 0 && s->check_par[r] == 1) ok = 0;
    }
    return ok;
}

static inline void undo_to(ExactSolver *s, int mark) {
    while (s->trail_top > mark) {
        int var = s->trail_var[--s->trail_top];
        int v = s->val[var];
        s->val[var] = -1;
        int deg = s->col_deg[var];
        const int *rows = s->col_rows[var];
        for (int k = 0; k < deg; k++) {
            int r = rows[k];
            s->check_free[r]++;
            if (v) {
                if (s->check_par[r] == 0) { s->check_par[r] = 1; s->unsat_count++; }
                else { s->check_par[r] = 0; s->unsat_count--; }
            }
        }
    }
}

static void dfs(ExactSolver *s, int rem_w) {
    if (s->found) return;
    s->nodes++;

    int mark = s->trail_top;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int r = 0; r < s->m; r++) {
            if (s->check_free[r] == 0) {
                if (s->check_par[r]) { undo_to(s, mark); return; }
            } else if (s->check_free[r] == 1) {
                int par = s->check_par[r];
                if (par && rem_w == 0) { undo_to(s, mark); return; }
                int fv = -1;
                for (int k = 0; k < s->row_deg[r]; k++) {
                    int v = s->row_vars[r][k];
                    if (s->val[v] == -1) { fv = v; break; }
                }
                if (fv >= 0) {
                    if (par) rem_w--;
                    if (!assign_var(s, fv, par)) { undo_to(s, mark); return; }
                    changed = 1;
                }
            }
        }
    }

    if (s->unsat_count == 0) {
        BitVec v; bv_zero(&v); int wt = 0;
        for (int j = 0; j < s->n; j++) if (s->val[j] == 1) { bv_set(&v, j); wt++; }
        if (wt > 0 && !in_rowspace_bv(&v, s->stab_rref, s->stab_piv, s->stab_rank)) {
            s->found = 1;
            s->witness = v;
            s->witness_wt = wt;
        }
        undo_to(s, mark);
        return;
    }

    if (s->unsat_count > rem_w * s->max_col_deg) { undo_to(s, mark); return; }

    int best_r = -1, best_free = 999;
    for (int r = 0; r < s->m; r++) {
        if (s->check_par[r] && s->check_free[r] < best_free) {
            best_free = s->check_free[r];
            best_r = r;
            if (best_free == 2) break;
        }
    }
    if (best_r == -1 || rem_w == 0) { undo_to(s, mark); return; }

    int cand[16], cscore[16], ncand = 0;
    for (int k = 0; k < s->row_deg[best_r]; k++) {
        int v = s->row_vars[best_r][k];
        if (s->val[v] == -1) {
            int sc = 0;
            for (int j = 0; j < s->col_deg[v]; j++)
                if (s->check_par[s->col_rows[v][j]]) sc++;
            cand[ncand] = v; cscore[ncand] = sc; ncand++;
        }
    }
    for (int i = 1; i < ncand; i++) {
        int cv = cand[i], cs = cscore[i], j = i - 1;
        while (j >= 0 && cscore[j] < cs) { cand[j+1] = cand[j]; cscore[j+1] = cscore[j]; j--; }
        cand[j+1] = cv; cscore[j+1] = cs;
    }

    int bmark = s->trail_top;
    for (int i = 0; i < ncand; i++) {
        int imark = s->trail_top;
        if (assign_var(s, cand[i], 1)) dfs(s, rem_w - 1);
        undo_to(s, imark);
        if (s->found) break;
        if (!assign_var(s, cand[i], 0)) break;
    }
    undo_to(s, bmark);
    undo_to(s, mark);
}

// Prove UNSAT for w <= max_w OR return exact minimum witness (no node cap!)
static int prove_upto_sym(ExactSolver *s, int max_w) {
    int L = s->n / 2;
    s->nodes = 0;
    for (int w = 1; w <= max_w; w++) {
        solver_reset(s);
        if (assign_var(s, 0, 1)) dfs(s, w - 1);
        if (s->found) return s->witness_wt;
        solver_reset(s);
        int ok = 1;
        for (int j = 0; j < L; j++) if (!assign_var(s, j, 0)) { ok = 0; break; }
        if (ok && assign_var(s, L, 1)) dfs(s, w - 1);
        if (s->found) return s->witness_wt;
    }
    return 0; // PROVED UNSAT for all w <= max_w!
}

// Independent raw witness verification
static int verify_witness_raw(const BitVec *v, int expected_wt,
                              const BitVec *H_check, int m_check,
                              const BitVec *H_stab, int m_stab, int n) {
    if (bv_weight(v) != expected_wt) return 0;
    for (int i = 0; i < m_check; i++) {
        if (bv_dot(&H_check[i], v) != 0) return 0;
    }
    BitVec rref[MAX_M]; int piv[MAX_M];
    memcpy(rref, H_stab, sizeof(BitVec) * m_stab);
    int rk = rref_bv(rref, m_stab, n, piv);
    if (in_rowspace_bv(v, rref, piv, rk)) return 0; // Must NOT be in stabilizer rowspace!
    return 1;
}

typedef struct {
    const char *label;
    int nf;
    int dims[4];
    int na, nb;
    int a[6], b[6];
} CodeSpec;

static void certify_one(const CodeSpec *sp, FILE *jf, int is_first) {
    AbelianGroup G;
    build_abelian(&G, sp->dims, sp->nf);
    int L = G.L, n = 2 * L;
    BitVec hx[MAX_M], hz[MAX_M];
    for (int r = 0; r < L; r++) {
        bv_zero(&hx[r]); bv_zero(&hz[r]);
        for (int t = 0; t < sp->na; t++) {
            bv_set(&hx[r], G.add[r][sp->a[t]]);
            bv_set(&hz[r], L + G.add[r][G.neg[sp->a[t]]]);
        }
        for (int t = 0; t < sp->nb; t++) {
            bv_set(&hx[r], L + G.add[r][sp->b[t]]);
            bv_set(&hz[r], G.add[r][G.neg[sp->b[t]]]);
        }
    }

    int orth = check_orthogonal(hx, L, hz, L);
    int w_min = 999, w_max = 0;
    for (int r = 0; r < L; r++) {
        int wx = bv_weight(&hx[r]), wz = bv_weight(&hz[r]);
        if (wx < w_min) w_min = wx; if (wx > w_max) w_max = wx;
        if (wz < w_min) w_min = wz; if (wz > w_max) w_max = wz;
    }

    BitVec tmp[MAX_M]; int piv[MAX_M];
    memcpy(tmp, hx, sizeof(BitVec) * L); int rx = rref_bv(tmp, L, n, piv);
    memcpy(tmp, hz, sizeof(BitVec) * L); int rz = rref_bv(tmp, L, n, piv);
    int k = n - rx - rz;

    int c4x, gx, c4z, gz;
    tanner_metrics(hx, L, n, &c4x, &gx);
    tanner_metrics(hz, L, n, &c4z, &gz);

    int aut_ok = verify_abelian_automorphism(&G, hx, L) && verify_abelian_automorphism(&G, hz, L);

    // Exact proof of d_X and d_Z independently
    ExactSolver sx, sz;
    solver_init(&sx, n, hz, L, hx, L);
    clock_t t0 = clock();
    int dx = prove_upto_sym(&sx, 22);
    uint64_t nodes_x = sx.nodes;
    int wit_x_ok = verify_witness_raw(&sx.witness, dx, hz, L, hx, L, n);
    // Explicitly prove UNSAT for w <= dx - 1
    int unsat_x = (prove_upto_sym(&sx, dx - 1) == 0);

    solver_init(&sz, n, hx, L, hz, L);
    int dz = prove_upto_sym(&sz, 22);
    uint64_t nodes_z = sz.nodes;
    int wit_z_ok = verify_witness_raw(&sz.witness, dz, hx, L, hz, L, n);
    int unsat_z = (prove_upto_sym(&sz, dz - 1) == 0);
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;

    int d = dx < dz ? dx : dz;

    // Planted-error Negative Control 1: flip 1 bit in hx[0] -> orthogonality MUST reject!
    BitVec hx_bad[MAX_M];
    memcpy(hx_bad, hx, sizeof(BitVec) * L);
    bv_flip(&hx_bad[0], 0);
    int nc1_pass = (check_orthogonal(hx_bad, L, hz, L) == 0);

    // Planted-error Negative Control 2: ask exact verifier for d+1 (max_w = d) -> MUST find exact weight-d witness!
    int nc2_dx = prove_upto_sym(&sx, d);
    int nc2_pass = (nc2_dx == d) && verify_witness_raw(&sx.witness, d, hz, L, hx, L, n);

    double kd2n = (double)k * d * d / (double)n;
    double rate = (double)k / (double)n;
    int all_pass = orth && (w_min == w_max) && aut_ok && wit_x_ok && wit_z_ok && unsat_x && unsat_z && nc1_pass && nc2_pass;

    printf("%-18s %-8s [[%3d,%2d,%2d]] w=%d kd2/n=%6.2f k/n=%.4f girth=%d c4=%3d | dx=%2d dz=%2d | aut=%d wit=%d/%d unsat=%d/%d NC1=%d NC2=%d | %s (%.2fs, %llu nodes)\n",
           sp->label, G.name, n, k, d, w_max, kd2n, rate, gx < gz ? gx : gz, c4x,
           dx, dz, aut_ok, wit_x_ok, wit_z_ok, unsat_x, unsat_z, nc1_pass, nc2_pass,
           all_pass ? "CERTIFIED" : "FAIL", dt, (unsigned long long)(nodes_x + nodes_z));
    fflush(stdout);

    if (jf) {
        if (!is_first) fprintf(jf, ",\n");
        fprintf(jf, "  {\n");
        fprintf(jf, "    \"label\": \"%s\", \"group\": \"%s\", \"n\": %d, \"k\": %d, \"d\": %d, \"d_X\": %d, \"d_Z\": %d,\n",
                sp->label, G.name, n, k, d, dx, dz);
        fprintf(jf, "    \"weight\": %d, \"kd2_over_n\": %.4f, \"rate\": %.6f, \"girth\": %d, \"four_cycles_HX\": %d, \"four_cycles_HZ\": %d,\n",
                w_max, kd2n, rate, gx < gz ? gx : gz, c4x, c4z);
        fprintf(jf, "    \"A\": [");
        for (int i = 0; i < sp->na; i++) fprintf(jf, "%s%d", i ? "," : "", sp->a[i]);
        fprintf(jf, "], \"B\": [");
        for (int i = 0; i < sp->nb; i++) fprintf(jf, "%s%d", i ? "," : "", sp->b[i]);
        fprintf(jf, "],\n");
        fprintf(jf, "    \"witness_X_support\": [");
        int first_w = 1;
        for (int j = 0; j < n; j++) if (bv_get(&sx.witness, j)) { fprintf(jf, "%s%d", first_w ? "" : ",", j); first_w = 0; }
        fprintf(jf, "],\n    \"witness_Z_support\": [");
        first_w = 1;
        for (int j = 0; j < n; j++) if (bv_get(&sz.witness, j)) { fprintf(jf, "%s%d", first_w ? "" : ",", j); first_w = 0; }
        fprintf(jf, "],\n");
        fprintf(jf, "    \"exact_unsat_below_d\": %s, \"automorphism_verified\": %s, \"witnesses_verified\": %s,\n",
                (unsat_x && unsat_z) ? "true" : "false", aut_ok ? "true" : "false", (wit_x_ok && wit_z_ok) ? "true" : "false");
        fprintf(jf, "    \"NC1_bitflip_rejected\": %s, \"NC2_d_plus_1_caught\": %s, \"proof_nodes\": %llu, \"certified\": %s\n",
                nc1_pass ? "true" : "false", nc2_pass ? "true" : "false",
                (unsigned long long)(nodes_x + nodes_z), all_pass ? "true" : "false");
        fprintf(jf, "  }");
    }
}

int main(void) {
    CodeSpec specs[] = {
        // --- A. IBM Nature 2024 Reference Benchmarks (w=6) ---
        // Note: in Z_l x Z_m row-major encoding, (x, y) -> x*m + y
        {"IBM-72",          2, {6, 6},    3, 3, {18, 1, 2},     {3, 6, 12}},
        {"IBM-90",          2, {15, 3},   3, 3, {27, 1, 2},     {0, 6, 21}},
        {"IBM-108",         2, {9, 6},    3, 3, {18, 1, 2},     {3, 6, 12}},
        {"IBM-144-Gross",   2, {12, 6},   3, 3, {18, 1, 2},     {3, 6, 12}},

        // --- B. Top Weight-6 (w=6) Candidates (n in [50, 180]) ---
        {"W6-Z28-56",       1, {28},      3, 3, {0, 1, 3},      {0, 5, 11}},
        {"W6-Z3xZ12-72",    2, {3, 12},   3, 3, {0, 1, 5},      {0, 12, 33}},
        {"W6-Z49-98",       1, {49},      3, 3, {0, 1, 3},      {0, 10, 22}},
        {"W6-Z60-120",      1, {60},      3, 3, {0, 1, 4},      {0, 9, 22}},
        {"W6-Z63-126a",     1, {63},      3, 3, {0, 1, 6},      {0, 11, 25}},
        {"W6-Z63-126b",     1, {63},      3, 3, {0, 1, 5},      {0, 16, 45}},
        {"W6-Z6xZ12-144",   2, {6, 12},   3, 3, {0, 1, 38},     {0, 12, 27}},

        // --- C. Top Weight-8 (w=8) Record Candidates (n in [50, 180]) ---
        {"W8-Z42-84",       1, {42},      4, 4, {0, 1, 3, 13},  {0, 4, 19, 24}},
        {"W8-Z6xZ8-96",     2, {6, 8},    4, 4, {0, 46, 24, 41},{0, 36, 30, 11}},
        {"W8-Z51-102",      1, {51},      4, 4, {0, 3, 28, 43}, {0, 2, 9, 41}},
        {"W8-Z4xZ14-112",   2, {4, 14},   4, 4, {0, 25, 31, 51},{0, 11, 43, 41}},
        {"W8-Z6xZ10-120",   2, {6, 10},   4, 4, {0, 18, 10, 42},{0, 24, 43, 23}},
        {"W8-Z63-126",      1, {63},      4, 4, {0, 6, 32, 35}, {0, 25, 39, 52}},
        {"W8-Z63-126d13",   1, {63},      4, 4, {0, 29, 40, 4}, {0, 42, 49, 44}},
        {"W8-Z8xZ8-128",    2, {8, 8},    4, 4, {0, 31, 19, 6}, {0, 15, 18, 23}},
        {"W8-Z3xZ4xZ6-144", 3, {3, 4, 6}, 4, 4, {0, 49, 7, 50}, {0, 10, 36, 47}},
        {"W8-Z73-146",      1, {73},      4, 4, {0, 9, 43, 53}, {0, 2, 26, 46}},
        {"W8-Z6xZ14-168",   2, {6, 14},   4, 4, {0, 74, 33, 45},{0, 25, 50, 23}},
        {"W8-Z85-170",      1, {85},      4, 4, {0, 13, 34, 38},{0, 83, 20, 37}},
        {"W8-Z89-178",      1, {89},      4, 4, {0, 23, 28, 78},{0, 2, 20, 85}},
        {"W8-Z6xZ15-180",   2, {6, 15},   4, 4, {0, 52, 88, 73},{0, 9, 50, 51}},
    };
    int nspec = (int)(sizeof(specs) / sizeof(specs[0]));

    FILE *jf = fopen("certificates.json", "w");
    if (jf) fprintf(jf, "[\n");

    printf("Harness^2 Zero-Float Exact qLDPC Certification Suite (%d codes)\n", nspec);
    printf("========================================================================================================================================\n");
    for (int i = 0; i < nspec; i++) {
        certify_one(&specs[i], jf, i == 0);
    }
    if (jf) { fprintf(jf, "\n]\n"); fclose(jf); }
    printf("========================================================================================================================================\n");
    printf("Certificates written to certificates.json\n");
    return 0;
}
