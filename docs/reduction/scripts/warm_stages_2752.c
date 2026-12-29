/* Optional multiplication timing for warm_stages_2752.py --shapes.
   No arithmetic result from this executable enters the proof. */
#include <gmp.h>
#include <stdio.h>
#include <time.h>

int main(void) {
    int rows, cols, groups;
    gmp_randstate_t state;
    gmp_randinit_default(state);
    mpz_t a, b, z;
    mpz_inits(a, b, z, NULL);
    double total[3] = {0};
    const int bits[3] = {192, 256, 384};
    while (scanf("%d%d%d", &rows, &cols, &groups) == 3) {
        if (rows <= 0 || rows > 435 || cols <= 0 || cols > 435 || groups <= 0)
            return 1;
        for (int j = 0; j < 3; ++j) {
            mpz_urandomb(a, state, bits[j] * rows * cols);
            mpz_urandomb(b, state, bits[j] * cols);
            mpz_mul(z, a, b);
            int count = 1 + 5000 / (rows * cols);
            clock_t t = clock();
            for (int i = 0; i < count; ++i)
                mpz_mul(z, a, b);
            total[j] += (double)(clock() - t) / CLOCKS_PER_SEC * groups / count;
        }
    }
    for (int j = 0; j < 3; ++j)
        printf("%d %.3f\n", bits[j], total[j]);
    mpz_clears(a, b, z, NULL);
    gmp_randclear(state);
    return ferror(stdin) || !feof(stdin);
}
