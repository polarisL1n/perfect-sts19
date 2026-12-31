/*
 * Independent finite cross-check. No calls to search.c, no certificate
 * data, no symmetry reduction until complete matchings have been tested.
 * Generate all 15!! matchings, then use connected components in the
 * partially known two-colour graphs to detect completed short cycles.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>

enum { N = 16, V = 19 };
typedef struct { int a, b; } Edge;
typedef struct { int len; Edge line[9]; } Link;
typedef struct {
    int all, disjoint, with_a, with_b, both;
    int triangle, twins, simultaneous, good, canonical;
    long long checks, short4, short6;
    int multiplicity[97];
} Census;

static int f[3][N];
static Census total;
static const char HEX[] = "0123456789abcdef";

static void require(bool ok, const char *msg) {
    if (!ok) {
        fprintf(stderr,"census: %s\n",msg);
        exit(EXIT_FAILURE);
    }
}
static void triangle(Link link[V], int p, int q, int r) {
    link[p].line[link[p].len++] = (Edge){q,r};
    link[q].line[link[q].len++] = (Edge){r,p};
    link[r].line[link[r].len++] = (Edge){p,q};
}
static inline int root(const int cells[V], int k) {
    while (cells[k] >= 0) k = cells[k];
    return k;
}
/* At this stage the only possible cycles have lengths 4, 6 and 16.
 * Record them by their component size, independently of chord tests.
 */
static int cycles(const Link link[V], int x, int y) {
    int cells[V], found = 0;
    for (int t = 0; t < V; ++t) cells[t] = -1;
    for (int i = 0; i < 2; ++i) {
        const Link *row = &link[i ? y : x];
        for (int t = 0; t < row->len; ++t) {
            int a = row->line[t].a, b = row->line[t].b;
            /* Excludes the common triple, when known, from both links. */
            if (a == x || a == y || b == x || b == y) continue;
            int p = root(cells,a), q = root(cells,b);
            if (p == q) {
                require(!found,"more than one cycle");
                found = -cells[p];
            } else {
                cells[p] += cells[q]; cells[q] = p;
            }
        }
    }
    ++total.checks;
    total.short4 += found == 4;
    total.short6 += found == 6;
    return found;
}
static bool hamiltonian(int i, int j) {
    int p = 0, len = 0;
    do { p = f[len % 2 ? j : i][p]; ++len; } while (p);
    return len == N;
}

/* Compare every ordered choice of two colours and start vertex.
 * Equality multiplicity gives the stabilizer size for the row action.
 */
static bool minimal(void) {
    int tied = 0;
    for (int x = 0; x < 3; ++x) for (int y = 0; y < 3; ++y) {
        if (x == y) continue;
        int z = 3-x-y;
        for (int r = 0; r < N; ++r) {
            int index[N], seq[N], p = r;
            for (int i = 0; i < N; ++i) {
                index[p] = i; seq[i] = p;
                p = f[i%2 ? y : x][p];
            }
            int result = 0;
            for (int i = 0; i < N && !result; ++i)
                result = index[f[z][seq[i]]] - f[2][i];
            if (result < 0) return false;
            if (!result) ++tied;
        }
    }
    require(tied > 0 && 96 % tied == 0,"invalid orbit size");
    ++total.multiplicity[96/tied];
    return true;
}

static void count_matching(void) {
    ++total.all;
    for (int i = 0; i < N; ++i)
        if (f[2][i] == f[0][i] || f[2][i] == f[1][i]) return;
    ++total.disjoint;
    bool long_a = hamiltonian(0,2), long_b = hamiltonian(1,2);
    total.with_a += long_a;
    total.with_b += long_b;
    if (!long_a || !long_b) return;
    ++total.both;

    Link link[V] = {0};
    triangle(link,16,17,18);
    unsigned neighbors[N] = {0};
    for (int c = 0; c < 3; ++c)
        for (int i = 0; i < N; ++i) {
            int j = f[c][i];
            neighbors[i] |= 1u << j;
            if (i < j) triangle(link,16+c,i,j);
        }
    bool has_tri = false, has_twins = false, chord2 = false, double3 = false;
    for (int i = 0; i < N; ++i) {
        chord2 |= f[2][i] == (i+2)%N;
        double3 |= f[2][i] == (i+3)%N && f[2][(i+2)%N] == (i+N-1)%N;
    }
    for (int x = 0; x < V; ++x) for (int y = x+1; y < V; ++y) {
        int length = cycles(link,x,y);
        if (x >= N) {
            require(length == 16,"bad centre-centre cycle");
        } else if (y >= N) {
            int c = y-N;
            bool tri = f[c][f[(c+1)%3][x]] == f[(c+2)%3][x];
            require(length == (tri ? 4 : 0),"triangle criterion");
            has_tri |= tri;
        } else {
            bool twin = neighbors[x] == neighbors[y];
            require(length == (twin ? 6 : 0),"twin criterion");
            has_twins |= twin;
        }
    }
    require(has_tri == chord2 && has_twins == double3,"chord criteria");
    total.triangle += has_tri;
    total.twins += has_twins;
    total.simultaneous += has_tri && has_twins;
    if (has_tri || has_twins) return;
    ++total.good;
    if (minimal()) {
        printf("%s\"",total.canonical++ ? ",\n" : "");
        for (int i = 0; i < N; ++i) putchar(HEX[f[2][i]]);
        putchar('"');
    }
}
static void visit(unsigned left) {
    if (!left) { count_matching(); return; }
    int i = __builtin_ctz(left);
    left ^= 1u << i;
    for (unsigned js = left; js; js &= js - 1) {
        int j = __builtin_ctz(js);
        f[2][i] = j; f[2][j] = i;
        visit(left ^ (1u << j));
    }
}
int main(void) {
    for (int i = 0; i < N; ++i) {
        f[0][i] = i ^ 1;
        f[1][i] = (i + (i%2 ? 1 : N-1))%N;
    }
    puts("{\"rows\": [");
    visit((1u<<N)-1);
    printf("],\n\"orbit_size_histogram\": {");
    int weighted = 0, n = 0;
    for (int i = 1; i <= 96; ++i) {
        int count = total.multiplicity[i];
        if (!count) continue;
        printf("%s\"%d\":%d",n ? "," : "",i,count);
        n += count; weighted += i*count;
    }
    require(weighted == total.good && n == total.canonical,"orbit sum");
    require(total.all == 2027025 && total.checks == 171LL*total.both,"census size");
    printf("},\n\"all\":%d,\"disjoint\":%d,\"with_a\":%d,\"with_b\":%d,"
           "\"both\":%d,\"triangle\":%d,\"twins\":%d,\"simultaneous\":%d,"
           "\"good\":%d,\"canonical\":%d,\"checked_pairs\":%lld,"
           "\"cycles4\":%lld,\"cycles6\":%lld}\n",
           total.all,total.disjoint,total.with_a,total.with_b,total.both,
           total.triangle,total.twins,total.simultaneous,total.good,
           total.canonical,total.checks,total.short4,total.short6);
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
