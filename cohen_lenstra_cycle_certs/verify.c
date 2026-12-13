/* Emit the same exact record as verify.py. Only timings go to stderr. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void fibres(void);
void odd(void);
void moments(void);
void rare(void);
void rounding(void);

/* Unsigned wraparound is part of SplitMix64. */
static int digit(void)
{
    static uint64_t state;
    uint64_t x;
    do {
        state += UINT64_C(0x9e3779b97f4a7c15);
        x = (state ^ (state >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
        x ^= x >> 31;
    } while (x == UINT64_MAX);
    return (int)(x % 5);
}

static void sample(void)
{
    int counts[7] = {0};
    for (int draw = 0; draw < 100000; ++draw) {
        /* Insert one vector at a time in an echelon basis. */
        int basis[6][6] = {{0}}, rank = 0;
        for (int i = 0; i < 6; ++i) {
            int v[6];
            for (int j = 0; j < 6; ++j) v[j] = digit();
            for (int j = 0; j < 6; ++j) {
                if (!v[j]) continue;
                if (!basis[j][j]) {
                    for (int u = j; u < 6; ++u) basis[j][u] = v[u];
                    ++rank;
                    break;
                }
                int first = v[j];
                for (int u = j+1; u < 6; ++u)
                    v[u] = (v[u]*basis[j][j] - first*basis[j][u] + 20) % 5;
            }
        }
        ++counts[6-rank];
    }
    putchar('[');
    for (int i = 0; i <= 6; ++i) printf("%s%d", i ? "," : "", counts[i]);
    putchar(']');
}

int main(void)
{
    fputs("{\"fibres\":", stdout);
    fibres();
    fputs(",\"matrices\":", stdout);
    moments();
    fputs(",\"odd\":", stdout);
    odd();
    fputs(",\"rare\":", stdout);
    rare();
    fputs(",\"rounding\":", stdout);
    rounding();
    fputs(",\"sample\":", stdout);
    sample();
    puts("}");
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
