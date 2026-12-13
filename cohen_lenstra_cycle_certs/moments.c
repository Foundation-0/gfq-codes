/* Count matrices by corank with independent column and border recurrences.
 * Keep each expectation over the common denominator of all matrices in
 * its class. The emitted arrays contain the integer numerators. */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

enum { ORDINARY, SYMMETRIC, ALTERNATING };
enum { N = 7, MAX_EXP = N * (N + 1), LARGE = 134217689, DRAWS = 100000 };

static void init_powers(mpz_t *powers, unsigned long q)
{
    mpz_init_set_ui(powers[0], 1);
    for (int j = 1; j <= MAX_EXP; ++j) {
        mpz_init(powers[j]);
        mpz_mul_ui(powers[j], powers[j-1], q);
    }
}

static void clear_powers(mpz_t *powers)
{
    for (int j = 0; j <= MAX_EXP; ++j) mpz_clear(powers[j]);
}

static void surjections(mpz_t out, mpz_t *powers, int r, int k)
{
    mpz_t factor;
    mpz_init(factor);
    mpz_set_ui(out, 1);
    for (int j = 0; j < k; ++j) {
        mpz_sub(factor, powers[r], powers[j]);
        mpz_mul(out, out, factor);
    }
    mpz_clear(factor);
}

/* For a fixed surjection, choose coordinates where it reads the first k
 * entries. To vanish on the image of the matrix it forces k zero rows.
 * Congruence also forces k zero columns for the two bilinear forms. */
static int free_entries(int n, int k, int kind)
{
    int r = n - k;
    if (kind == ORDINARY) return n * r;
    return r * (kind == SYMMETRIC ? r + 1 : r - 1) / 2;
}

static void rank_counts(mpz_t *counts, mpz_t *powers, int n, int kind,
                        unsigned long q)
{
    mpz_t next[N + 1], outside, inside;
    for (int r = 0; r <= n; ++r) mpz_init(next[r]);
    mpz_inits(outside, inside, NULL);

    /* Start with n empty rows for ordinary matrices, or the empty form. */
    mpz_set_ui(counts[kind == ORDINARY ? n : 0], 1);
    for (int j = 0; j < n; ++j) {
        int dim = kind == ORDINARY ? n : j;
        for (int r = 0; r <= n; ++r) mpz_set_ui(next[r], 0);
        for (int r = 0; r <= dim; ++r) {
            /* A vector in the column span has q^(dim-r) choices. */
            mpz_mul(inside, counts[r], powers[dim-r]);
            if (kind == ORDINARY) {
                mpz_add(next[r], next[r], inside);
            } else {
                /* One diagonal value leaves the rank unchanged. For a
                 * symmetric border the other q-1 choices add one rank. */
                mpz_add(next[r+1], next[r+1], inside);
                if (kind == SYMMETRIC) mpz_addmul_ui(next[r], inside, q-1);
            }

            /* Outside the span, a new column adds one rank and a border
             * adds two. In both cases the corank falls by one. */
            if (r) {
                mpz_sub(outside, powers[dim], powers[dim-r]);
                if (kind == SYMMETRIC) mpz_mul_ui(outside, outside, q);
                mpz_addmul(next[r-1], counts[r], outside);
            }
        }
        for (int r = 0; r <= n; ++r) mpz_swap(counts[r], next[r]);
    }
    mpz_clears(outside, inside, NULL);
    for (int r = 0; r <= n; ++r) mpz_clear(next[r]);
}

static void verify_moments(mpz_t *counts, mpz_t *powers, int n, int kind,
                           mpz_t *sur, mpz_t *hom)
{
    mpz_t choose[N + 2], term, expected;
    for (int i = 0; i <= n + 1; ++i) mpz_init_set_ui(choose[i], i == 0);
    mpz_inits(term, expected, NULL);
    for (int k = 0; k <= n + 1; ++k) {
        mpz_set_ui(expected, 0);
        for (int r = 0; r <= n; ++r) {
            mpz_addmul(hom[k], counts[r], powers[k*r]);
            if (r < k) continue;
            surjections(term, powers, r, k);
            mpz_addmul(sur[k], counts[r], term);
            if (r == n) mpz_mul(expected, term, powers[free_entries(n, k, kind)]);
        }
        /* At k = 0 this checks normalisation. */
        if (mpz_cmp(sur[k], expected)) {
            fputs("Surjection sum failed\n", stderr);
            exit(EXIT_FAILURE);
        }

        /* Group maps by their image subspace. Update the Gaussian
         * binomials in descending dimension to use the previous row. */
        for (int j = k; j > 0; --j) {
            mpz_mul(choose[j], choose[j], powers[j]);
            mpz_add(choose[j], choose[j], choose[j-1]);
        }
        mpz_set_ui(expected, 0);
        for (int j = 0; j <= k; ++j) mpz_addmul(expected, choose[j], sur[j]);
        if (mpz_cmp(hom[k], expected)) {
            fputs("Hom sum failed\n", stderr);
            exit(EXIT_FAILURE);
        }
    }
    mpz_clears(term, expected, NULL);
    for (int i = 0; i <= n + 1; ++i) mpz_clear(choose[i]);
}

static void emit_and_clear(mpz_t *data, int length)
{
    putchar('[');
    for (int i = 0; i < length; ++i) {
        if (i) putchar(',');
        mpz_out_str(stdout, 10, data[i]);
        mpz_clear(data[i]);
    }
    putchar(']');
}

void moments(void)
{
    const unsigned long fields[] = {2, 3, 5, 7, LARGE};
    mpz_t powers[MAX_EXP + 1], counts[N + 1], sur[N + 2], hom[N + 2];
    putchar('[');
    for (size_t i = 0; i < sizeof(fields) / sizeof(fields[0]); ++i) {
        unsigned long q = fields[i];
        init_powers(powers, q);
        for (int n = 0; n <= N; ++n) {
            for (int kind = ORDINARY; kind <= ALTERNATING; ++kind) {
                for (int j = 0; j <= n; ++j) mpz_init(counts[j]);
                for (int j = 0; j <= n + 1; ++j) mpz_inits(sur[j], hom[j], NULL);
                rank_counts(counts, powers, n, kind, q);
                verify_moments(counts, powers, n, kind, sur, hom);
                if (i || n || kind) putchar(',');
                printf("[%lu,%d,%d,", q, n, kind);
                emit_and_clear(counts, n+1);
                putchar(',');
                emit_and_clear(sur, n+2);
                putchar(',');
                emit_and_clear(hom, n+2);
                putchar(']');
            }
        }
        clear_powers(powers);
    }
    putchar(']');
}

static void fraction(mpq_t out, const mpz_t num, const mpz_t den)
{
    mpq_set_num(out, num);
    mpq_set_den(out, den);
    mpq_canonicalize(out);
}

static void emit_fraction(const mpq_t x)
{
    putchar('"');
    mpq_out_str(stdout, 10, x);
    putchar('"');
}

void rare(void)
{
    const int n = 6;
    mpz_t powers[MAX_EXP + 1], counts[7], num;
    mpq_t p, mean, sum, term, factor, lo;
    init_powers(powers, 5);
    mpz_init(num);
    mpq_inits(p, mean, sum, term, factor, lo, NULL);
    for (int r = 0; r <= n; ++r) mpz_init(counts[r]);
    rank_counts(counts, powers, n, ORDINARY, 5);
    putchar('[');
    for (int k = 3; k <= 4; ++k) {
        mpz_set_ui(num, 0);
        for (int r = k; r <= n; ++r) mpz_add(num, num, counts[r]);
        fraction(p, num, powers[n*n]);
        surjections(num, powers, n, k);
        fraction(mean, num, powers[n*k]);

        if (k > 3) putchar(',');
        putchar('[');
        emit_fraction(p);
        putchar(',');
        emit_fraction(mean);
        fputs(",[", stdout);
        mpq_set_ui(sum, 0, 1);
        for (int r = k; r <= n; ++r) {
            surjections(num, powers, r, k);
            mpz_mul(num, num, counts[r]);
            fraction(term, num, powers[n*n]);
            mpq_add(sum, sum, term);
            if (r > k) putchar(',');
            emit_fraction(term);
        }
        if (!mpq_equal(sum, mean)) {
            fputs("Rare stratum sum failed\n", stderr);
            exit(EXIT_FAILURE);
        }

        /* Consecutive inclusion-exclusion bounds on the probability of
         * no hits. Generate binomial terms by their successive ratios. */
        mpq_set_ui(term, 1, 1);
        mpq_set(sum, term);
        for (int j = 1; j <= 6; ++j) {
            mpq_set_si(factor, j - DRAWS - 1, j);
            mpq_canonicalize(factor);
            mpq_mul(term, term, factor);
            mpq_mul(term, term, p);
            mpq_add(sum, sum, term);
            if (j == 5) mpq_set(lo, sum);
        }
        if (mpq_sgn(lo) <= 0 || mpq_cmp(lo, sum) >= 0 || mpq_cmp_ui(sum, 1, 1) >= 0) {
            fputs("Miss probability bounds failed\n", stderr);
            exit(EXIT_FAILURE);
        }
        fputs("],", stdout);
        emit_fraction(lo);
        putchar(',');
        emit_fraction(sum);
        putchar(']');
    }
    putchar(']');
    mpq_clears(p, mean, sum, term, factor, lo, NULL);
    mpz_clear(num);
    for (int r = 0; r <= n; ++r) mpz_clear(counts[r]);
    clear_powers(powers);
}

void rounding(void)
{
    _Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 &&
                   DBL_MIN_EXP == -1021 && DBL_MAX_EXP == 1024 &&
                   DBL_HAS_SUBNORM == 1, "Requires binary64");
    mpz_t powers[MAX_EXP + 1], num;
    mpq_t gap, tail, half;
    init_powers(powers, LARGE);
    mpz_init(num);
    mpq_inits(gap, tail, half, NULL);
    surjections(num, powers, 7, 3);
    mpz_sub(num, powers[21], num);
    fraction(gap, num, powers[21]);
    mpz_set_ui(num, 1);
    fraction(tail, num, powers[49]);

    /* Exact midpoint tests for rounding to one and to zero. The
     * floating-point calculation below evaluates the product directly. */
    mpq_set_ui(half, 1, 1);
    mpq_div_2exp(half, half, 54);
    int near_one = mpq_sgn(gap) > 0 && mpq_cmp(gap, half) < 0;
    mpq_div_2exp(half, half, 1075 - 54);
    int near_zero = mpq_sgn(tail) > 0 && mpq_cmp(tail, half) < 0;
    double direct = 1.0;
    for (int j = 0; j < 3; ++j) direct *= 1.0 - pow(LARGE, j-7);
    if (!near_one || !near_zero || direct != 1.0 ||
        mpq_get_d(gap) <= 0.0 || pow(LARGE, -49) != 0.0) {
        fputs("Binary64 check failed\n", stderr);
        exit(EXIT_FAILURE);
    }
    putchar('[');
    emit_fraction(gap);
    putchar(',');
    emit_fraction(tail);
    putchar(']');
    mpq_clears(gap, tail, half, NULL);
    mpz_clear(num);
    clear_powers(powers);
}
