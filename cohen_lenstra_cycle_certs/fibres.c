/* Direct oriented incidence sweeps. The input gives the number of pairs,
 * then q, n, m and two lists of m (tail, head) pairs, all zero-based. */
#include <ctype.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { V = 15, E = 18, MAX_FIBRE = 27 };

typedef struct { int a, b; } Edge;
typedef struct { unsigned char sector, weights[MAX_FIBRE]; } Row;

static void require(int ok)
{
    if (!ok) {
        fputs("Invalid graph input, fibre size or allocation\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static int number(void)
{
    int c;
    do { c = getchar(); } while (isspace(c));
    require(isdigit(c));
    int v = 0;
    do {
        v = 10 * v + c - '0';
        require(v <= 10000);
        c = getchar();
    } while (isdigit(c));
    require(c == EOF || isspace(c));
    return v;
}

static int power(int q, int n)
{
    int a = 1;
    while (n-- > 0) a *= q;
    return a;
}

/* The final vertex is redundant because the boundary sums to zero.
 * Adding one to a base-q edge digit subtracts one at its tail and
 * adds one at its head, even on a carry. */
static void sweep(int q, int n, int m, const Edge *edges, int words,
                  int size, unsigned char *hist)
{
    int place[V] = {1}, out[V] = {0}, x[E] = {0};
    for (int i = 1; i < n - 1; ++i) place[i] = q * place[i-1];
    int key = 0, wt = 0;
    for (int t = 0; ; ++t) {
        unsigned char *bin = hist + key * (m + 1) + wt;
        require(*bin < size);
        ++*bin;
        if (t + 1 == words) break;
        for (int e = 0; ; ++e) {
            int a = edges[e].a, b = edges[e].b;
            key += (out[a] == 0 ? q - 1 : -1) * place[a];
            key += (out[b] == q - 1 ? 1 - q : 1) * place[b];
            if (--out[a] < 0) out[a] = q - 1;
            if (++out[b] == q) out[b] = 0;
            if (x[e] == 0) ++wt;
            if (++x[e] < q) break;
            x[e] = 0;
            --wt;
        }
    }
}

static int by_weights(const void *a, const void *b)
{
    return memcmp(((const Row *)a)->weights, ((const Row *)b)->weights, MAX_FIBRE);
}

static Row *read_graph(int q, int n, int m, int count, int size, clock_t *ticks)
{
    Edge edges[E];
    int seen[V][V] = {{0}};
    for (int e = 0; e < m; ++e) {
        int a = number(), b = number();
        require(a < n && b < n && a != b && !seen[a][b]);
        seen[a][b] = seen[b][a] = 1;
        edges[e] = (Edge){a, b};
    }
    unsigned char *hist = calloc(count, m + 1);
    Row *rows = calloc(count, sizeof(Row));
    require(hist && rows);
    clock_t start = clock();
    sweep(q, n, m, edges, count * size, size, hist);
    *ticks += clock() - start;

    for (int i = 0; i < count; ++i) {
        int sum = 0, weight = 0;
        for (int d = i; d; d /= q) {
            sum += d % q;
            weight += (d % q != 0);
        }
        rows[i].sector = weight + (sum % q != 0);
        int k = 0;
        for (int w = 0; w <= m; ++w) {
            int multiplicity = hist[i * (m + 1) + w];
            require(k + multiplicity <= size);
            memset(rows[i].weights + k, w, multiplicity);
            k += multiplicity;
        }
        require(k == size);
    }
    free(hist);
    qsort(rows, count, sizeof(Row), by_weights);
    return rows;
}

/* Stable counting sort restores the sectors while keeping weights sorted.
 * FNV-1a is for replay only. Equality uses every byte of every record. */
static uint64_t sectors(Row *rows, int count, int size, int *classes)
{
    int starts[V + 2] = {0};
    Row *sorted = malloc(count * sizeof(Row));
    require(sorted != NULL);
    for (int i = 0; i < count; ++i) ++starts[1 + rows[i].sector];
    for (int i = 1; i <= V; ++i) starts[i] += starts[i-1];
    for (int i = 0; i < count; ++i) sorted[starts[rows[i].sector]++] = rows[i];
    uint64_t hash = UINT64_C(14695981039346656037);
    *classes = 0;
    for (int i = 0; i < count; ++i) {
        rows[i] = sorted[i];
        if (!i || rows[i].sector != rows[i-1].sector ||
            by_weights(rows+i, rows+i-1)) ++*classes;
        hash = (hash ^ rows[i].sector) * UINT64_C(1099511628211);
        for (int j = 0; j < size; ++j)
            hash = (hash ^ rows[i].weights[j]) * UINT64_C(1099511628211);
    }
    free(sorted);
    return hash;
}

void fibres(void)
{
    int cases = number();
    uint64_t checked = 0;
    clock_t start = clock(), ticks = 0;
    putchar('[');
    for (int i = 0; i < cases; ++i) {
        int q = number(), n = number(), m = number(), k = m - n + 1;
        require(n >= 2 && k >= 0);
        require((q == 2 && n <= V && m <= E && k <= 4) ||
                (q == 3 && n <= 13 && m <= 15 && k <= 3));
        int count = power(q, n - 1), size = power(q, k);
        Row *a = read_graph(q, n, m, count, size, &ticks);
        Row *b = read_graph(q, n, m, count, size, &ticks);
        checked += 2 * count * size;
        int plain = 1, grouped = 1, ca, cb;
        for (int j = 0; j < count; ++j)
            if (by_weights(a+j, b+j)) plain = 0;
        uint64_t ha = sectors(a, count, size, &ca);
        uint64_t hb = sectors(b, count, size, &cb);
        for (int j = 0; j < count; ++j)
            if (a[j].sector != b[j].sector || by_weights(a+j, b+j)) grouped = 0;
        printf("%s[%d,%d,%d,%d,%d,%d,%d,%d,%" PRIu64 ",%" PRIu64 "]",
               i ? "," : "", q, n, m, count, ca, cb, plain, grouped, ha, hb);
        free(a);
        free(b);
    }
    putchar(']');
    double elapsed = (double)(clock() - start) / CLOCKS_PER_SEC;
    if (ticks > 0 && elapsed > 0)
        fprintf(stderr, "%" PRIu64 " edge assignments, %.2f M/s sweep, "
                "%.2f M/s including comparison (CPU)\n", checked,
                checked * 1e-6 * CLOCKS_PER_SEC / ticks, checked * 1e-6 / elapsed);
}

/* Independent odd-field witnesses. Enumerate words of fixed small support,
 * keeping oriented charges in Z and reducing at the leaves. */
static int coefficient(const Edge *es, int m, int q, int *x, int start,
                       int remaining, int sector, int units)
{
    if (!remaining) {
        int w = 0;
        for (int j = 0; j < V; ++j) w += x[j] % q != 0;
        return w == sector;
    }
    int sum = 0;
    for (int i = start; i <= m-remaining; ++i) {
        int a = es[i].a, b = es[i].b;
        for (int t = 1; t < (units ? 2 : q); ++t) {
            x[a] -= t;
            x[b] += t;
            sum += coefficient(es, m, q, x, i+1, remaining-1, sector, units);
            x[a] += t;
            x[b] -= t;
        }
    }
    return sum;
}

void odd(void)
{
    int cases = number();
    putchar('[');
    for (int i = 0; i < cases; ++i) {
        int q = number(), n = number(), m = number(), k = m-n+1;
        require((q == 3 || q == 5) && n <= V && m <= E && k >= 2 && 3*k <= m);
        int h[2], c[2], z[2], x[V] = {0};
        Edge es[E];
        for (int g = 0; g < 2; ++g) {
            for (int j = 0; j < m; ++j) {
                int a = number(), b = number();
                require(a < b && b < n);
                es[j] = (Edge){a, b};
            }
            h[g] = coefficient(es, m, q, x, 0, 5, 4, 0);
            c[g] = coefficient(es, m, q, x, 0, 2, 2, 1);
            z[g] = coefficient(es, m, q, x, 0, 3, 0, 1);
        }
        es[2] = (Edge){es[2].b, es[2].a};
        int flip = coefficient(es, m, q, x, 0, 3, 0, 1);
        require(h[0] != h[1] && c[0] != c[1] && !z[0] && !z[1] && flip == 1);
        printf("%s[%d,%d,%d,%d,%d,%d,%d,%d,%d]", i ? "," : "",
               q, k, h[0], h[1], c[0], c[1], z[0], z[1], flip);
    }
    putchar(']');
}
