/*
 * Untrusted STS(19) certificate writer. C11 with GCC/Clang bit builtins.
 *
 * The search protocol and the scoring/tie rules reproduce the Goldbach
 * computation. This implementation uses value-copy states, an explicit
 * mask of short-cycle conflicts (separate from pair occupancy) and a
 * stream of third matchings supplied by the independent front end.
 * A full solution or an unexplainable exclusion aborts construction.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

enum { SIDE = 16, SIZE = 19, ALPHA = 16, BETA = 17, GAMMA = 18,
       UNKNOWN = 19, INFTY = 9999999, TOP = 10, NUMPAIRS = 120 };
typedef uint16_t Set;
typedef uint64_t Count;
typedef struct {
    uint8_t map[SIZE][SIZE];
    Set free_at[SIDE];                 /* unknown off-diagonal pairs */
    Set bad[SIDE][SIDE];               /* excluded triples, symmetric */
} Board;
typedef struct { int x, y, k, bits, rank; } Pivot;
typedef struct {
    Count nodes, terminal, singleton, branching, edges, cycle[3];
    Count grading, rollout, max_depth;
} Profile;
typedef struct {
    uint8_t *data;
    size_t bits, bytes;
    Profile count;
    int slack;
} Writer;

static void fail(const char *what) {
    fprintf(stderr, "search: %s\n", what);
    exit(EXIT_FAILURE);
}
static inline Set bit(int i) { return (Set)(1u << i); }
static inline int pop(Set s) { return __builtin_popcount((unsigned)s); }
static inline int first(Set s) { return __builtin_ctz((unsigned)s); }
static inline Set tail(Set s) { return (Set)(s & (s - 1)); }

static inline Set domain(const Board *b, int i, int j) {
    return b->free_at[i] & b->free_at[j];
}
static inline Set legal(const Board *b, int i, int j) {
    return domain(b, i, j) & ~b->bad[i][j];
}
static inline void exclude(Board *b, int i, int j, int k) {
    b->bad[i][j] |= bit(k); b->bad[j][i] |= bit(k);
    b->bad[i][k] |= bit(j); b->bad[k][i] |= bit(j);
    b->bad[j][k] |= bit(i); b->bad[k][j] |= bit(i);
}

/* In each two-colour graph including the new edge u--v of colour x,
 * grow both ends of that edge to maximal alternating paths. A path
 * of 3, 5 or 7 edges gives a forbidden closing triple. Only triples
 * contained in the sixteen outside points can still be added by DFS.
 * The same incremental bookkeeping runs when loading the fixed edges.
 */
static inline void update_paths(Board *b, int x, int u, int v) {
    for (int d = 0; d < SIZE; ++d) {
        if (d == x || d == u || d == v) continue;
        int a = u, z = v, len = 1, ca = d, cz = d;
        while (len < 8 && b->map[ca][a] != UNKNOWN) {
            a = b->map[ca][a];
            if (a == v) break;  /* already a cycle, no loose ends */
            ca = x + d - ca;
            ++len;
        }
        if (a == v || len >= 8) continue;
        while (len < 8 && b->map[cz][z] != UNKNOWN) {
            z = b->map[cz][z];
            cz = x + d - cz;
            ++len;
        }
        if (len > 1 && len < 8 && ca == cz && a < SIDE && z < SIDE &&
            ca < SIDE && a != z && a != ca && z != ca)
            exclude(b, ca, a, z);
    }
}
static inline void assign(Board *b, int x, int y, int z) {
    b->map[x][y] = b->map[y][x] = (uint8_t)z;
    if (x < SIDE && y < SIDE) {
        b->free_at[x] &= ~bit(y);
        b->free_at[y] &= ~bit(x);
    }
}
static inline void add(Board *b, int i, int j, int k) {
    assign(b, i, j, k); assign(b, j, k, i); assign(b, k, i, j);
    update_paths(b, i, j, k);
    update_paths(b, j, k, i);
    update_paths(b, k, i, j);
}
static void start(Board *b, const char *s) {
    const char *hex = "0123456789abcdef";
    int mate[SIDE];
    if (strlen(s) != SIDE) fail("expected 16 lowercase hex digits");
    for (int p = 0; p < SIDE; ++p) {
        const char *digit = strchr(hex, s[p]);
        if (!digit) fail("bad digit in matching");
        mate[p] = (int)(digit - hex);
    }
    memset(b, 0, sizeof(*b));
    memset(b->map, UNKNOWN, sizeof(b->map));
    for (int p = 0; p < SIDE; ++p) b->free_at[p] = (Set)~bit(p);
    add(b, ALPHA, BETA, GAMMA);
    for (int p = 0; p < SIDE; ++p)
        add(b, p % 2 ? BETA : ALPHA, p, (p+1)%SIDE);
    for (int p = 0; p < SIDE; ++p) {
        int q = mate[p];
        if (mate[q] != p || q == p || (q+1)%SIDE == p || (p+1)%SIDE == q)
            fail("third matching is invalid");
        if (p < q) add(b, GAMMA, p, q);
    }
}

/* The compatibility target includes deterministic tie-breaking, down
 * to the order of slots moved by partial selection sort. Preserve a slot
 * provisionally admitted by the running minimum even if its final rank
 * is infinity. The ranking is a heuristic, never a proof obligation.
 */
static inline int immediate(const Board *b, int i, int j, int k) {
    return 8 + k + 7 * (pop(domain(b, i, j)) - k);
}
static inline int estimate(const Board *b) {
    int degree = 99, rejected = 99, n[17] = {0};
    for (int i = 1; i < SIDE; ++i) {
        for (Set js = b->free_at[i] & (bit(i)-1); js; js = tail(js)) {
            int j = first(js);
            int c = pop(legal(b,i,j));
            if (!c) return immediate(b,i,j,0);
            ++n[c];
            if (c < degree) {
                degree = c;
                rejected = pop(domain(b,i,j)) - c;
            }
        }
    }
    return 8 + 7*rejected + 24*degree +
           (degree == 1 ? 120/(n[1]+1) : 240/(n[2]+1)) +
           96/(n[2]+1) + 72/(n[3]+1);
}

/* Cheapest immediate split among pairs of minimum legal degree. */
static inline Pivot greedy(const Board *b) {
    Pivot best = {-1,-1,99,INFTY,0};
    for (int i = 1; i < SIDE; ++i) {
        for (Set js = b->free_at[i] & (bit(i)-1); js; js = tail(js)) {
            int j = first(js), c = pop(legal(b,i,j));
            if (c > best.k) continue;
            int cost = immediate(b,i,j,c);
            if (c < best.k || cost < best.bits)
                best = (Pivot){i,j,c,cost,0};
            if (cost == 8) return best;
        }
    }
    return best;
}

/* Greedy descendant cost, only distinguishing values below the bound.
 * The recursive cost is an upper estimate of what that particular
 * greedy schedule emits, not a bound on all possible proof trees.
 */
static int preview(const Board *b, Pivot p, int bound, Profile *counts) {
    int value = p.bits;
    if (p.x < 0 || value + 8*p.k >= bound) return bound;
    for (Set cs = legal(b,p.x,p.y); cs; cs = tail(cs)) {
        Board child = *b;
        add(&child,p.x,p.y,first(cs));
        ++counts->rollout;
        value += preview(&child,greedy(&child),bound-value,counts);
        if (value >= bound) break;
    }
    return value;
}
static Pivot choose(const Board *b, Writer *w) {
    if (w->slack < 0) return greedy(b);
    Pivot slot[NUMPAIRS];
    Pivot best = {-1,-1,99,INFTY,0};
    int n = 0, low = 99;
    for (int i = 1; i < SIDE; ++i) {
        for (Set js = b->free_at[i] & (bit(i)-1); js; js = tail(js)) {
            int j = first(js), k = pop(legal(b,i,j));
            if (k > low + w->slack) continue;
            Pivot p = {i,j,k,immediate(b,i,j,k),INFTY};
            if (k < low) low = k;
            if (k) slot[n++] = p;
            else if (p.bits < best.bits) best = p;
        }
    }
    if (!low) return best;
    for (int t = 0; t < n; ++t) {
        Pivot *p = &slot[t];
        if (p->k > low + w->slack) continue;
        p->rank = p->bits;
        for (Set cs = legal(b,p->x,p->y); cs; cs = tail(cs)) {
            Board child = *b;
            add(&child,p->x,p->y,first(cs));
            ++w->count.grading;
            p->rank += estimate(&child);
        }
    }
    int limit = INFTY;
    for (int r = 0; r < n && r < TOP; ++r) {
        int t = r;
        for (int u = r+1; u < n; ++u)
            if (slot[u].rank < slot[t].rank) t = u;
        Pivot p = slot[t];
        if (p.rank == INFTY) break;
        slot[t] = slot[r];
        int score = preview(b,p,limit,&w->count);
        if (score < limit) { limit = score; best = p; }
    }
    return best;
}

static void write_bits(Writer *w, unsigned v, unsigned k) {
    if ((v >> k) != 0) fail("field exceeds its width");
    if (w->bits/8 + 2 > w->bytes) {
        size_t n = 2*w->bytes + 4096;
        if (n < w->bytes) fail("certificate too large");
        uint8_t *a = realloc(w->data, n);
        if (!a) fail("out of memory");
        memset(a+w->bytes, 0, n-w->bytes);
        w->bytes = n;
        w->data = a;
    }
    size_t j = w->bits / 8;
    unsigned z = v << (w->bits % 8);
    w->data[j] |= (uint8_t)z;
    w->data[j+1] |= (uint8_t)(z >> 8);
    w->bits += k;
}
static void explain(const Board *b, int i, int j, int k, Writer *w) {
    const int anchors[] = {i,j,k}, starts[] = {j,i,i}, ends[] = {k,k,j};
    for (int o = 0; o < 3; ++o) {
        int x = anchors[o];
        for (int d = 0; d < SIZE; ++d) {
            if (d == i || d == j || d == k) continue;
            int v = starts[o];
            for (int t = 1; t <= 7; ++t) {
                v = b->map[t % 2 ? d : x][v];
                if (v == UNKNOWN) break;
                if (t >= 3 && t % 2 && v == ends[o]) {
                    write_bits(w, 1 + 2*(19*o + d), 7);
                    ++w->count.cycle[(t-3)/2];
                    return;
                }
            }
        }
    }
    fail("no short-cycle witness");
}
static void search(const Board *b, Writer *w, int depth) {
    Pivot p = choose(b,w);
    if (p.x < 0) fail("no pivot: solution or failed lookahead");
    if (depth > 34) fail("Lean verification fuel exceeded");
    Profile *q = &w->count;
    ++q->nodes;
    if ((Count)depth > q->max_depth) q->max_depth = (Count)depth;
    if (!p.k) ++q->terminal;
    else if (p.k == 1) ++q->singleton;
    else ++q->branching;
    write_bits(w,p.x + 16*p.y,8);
    for (Set cs = domain(b,p.x,p.y); cs; cs = tail(cs)) {
        int c = first(cs);
        if (b->bad[p.x][p.y] & bit(c)) {
            explain(b,p.x,p.y,c,w);
        } else {
            Board child = *b;
            add(&child,p.x,p.y,c);
            write_bits(w,0,1);
            ++q->edges;
            search(&child,w,depth+1);
        }
    }
}

/* One matching per input line. Output rows are whitespace-separated:
 * matching, slack, payload length, hex integer with terminator, then
 * nodes, terminal, singleton, branching, edges, C4, C6, C8, one-step
 * estimates, bounded-rollout placements, max depth (root depth 1).
 */
int main(int argc, char **argv) {
    if (argc != 2 || (strcmp(argv[1],"0") && strcmp(argv[1],"1") &&
                      strcmp(argv[1],"-1"))) fail("expected slack -1, 0 or 1");
    char s[128];
    while (scanf("%127s",s) == 1) {
        Writer w = {0};
        w.slack = atoi(argv[1]);
        Board root;
        start(&root,s);
        search(&root,&w,1);
        Profile q = w.count;
        if (q.edges+1 != q.nodes ||
            8*q.nodes + q.edges + 7*(q.cycle[0]+q.cycle[1]+q.cycle[2]) != w.bits)
            fail("inconsistent counters");
        printf("%s %d %zu ",s,w.slack,w.bits);
        write_bits(&w,1,1);
        size_t pos = (w.bits-1)/8;
        printf("%x", (unsigned)w.data[pos]);
        while (pos) printf("%02x", (unsigned)w.data[--pos]);
        printf(" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64
               " %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
               q.nodes,q.terminal,q.singleton,q.branching,q.edges,
               q.cycle[0],q.cycle[1],q.cycle[2],q.grading,q.rollout,q.max_depth);
        free(w.data);
        if (fflush(stdout)) fail("output error");
    }
    if (ferror(stdin)) fail("input error");
    return EXIT_SUCCESS;
}
