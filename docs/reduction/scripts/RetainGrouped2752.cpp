// Numerical estimate for the grouped bound in RetainGrouped2752.md.
// Reuse the replay's input checks, menu recurrence and positive thermal shifts.
// Renaming the unused entry point removes C++'s implicit return from main.
#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#endif
#define main ungrouped_replay
#include "RetainDelta2752.cpp"
#undef main
#ifdef __clang__
#pragma clang diagnostic pop
#endif

namespace grouped {
FILE *dump = nullptr;

// Optional dyadic trial. Every output integer is an upper endpoint.
double roundUp(double x, int shift) {
    return ldexp(ceil(ldexp(x, shift)), -shift);
}
void digit(double x, int shift) {
    double value = ldexp(x, shift);
    assert(isfinite(value) && value >= 0 && value == floor(value));
    fprintf(dump, " %.0f", value);
}
void grids() {
    for (int k = 0; k < D; ++k) {
        for (int n = 0; n <= k; ++n)
            for (int t = 0; t <= n; ++t)
                for (int j = 0; j <= k; ++j) {
                    int shift = 32 + 8*n;
                    for (auto &book : lane)
                        for (double &x : book[k][n][t][j])
                            x = roundUp(x, shift);
                    for (auto &mask : A[k][n][t][j])
                        for (double &x : mask)
                            x = roundUp(x, shift);
                    for (double &x : B[k][n][t][j])
                        x = roundUp(x, shift);
                }
        for (int c = 0; c < 7; ++c)
            init[c][k] = roundUp(init[c][k], 74 - 8*k);
    }
}
void header() {
    for (int c = 0; c <= min(6, q); ++c) {
        fprintf(dump, "T %d", c);
        for (int i = 0; i <= q-c; ++i)
            digit(init[c][i], 74 - 8*i);
        fputc('\n', dump);
    }
    for (int h = 0; h <= q; ++h)
        for (int b = 0; b <= min(25, h); ++b)
            for (int v = 0; v < 16; ++v) {
                fprintf(dump, "D %d %d %d", h, b, v);
                for (int c = 0; c <= min(6, h); ++c) {
                    double w = 0;
                    for (int t = 0; t <= b; ++t)
                        w = max(w, B[h][b][t][c][v]);
                    digit(w, 32 + 8*b);
                }
                fputc('\n', dump);
            }
}
void roundState(State &a) {
    if (dump)
        states(a, [&](int k,int i,int g,int c,int f,int m,int h,double z) {
            a[k][i][g][c][f][m][h] = roundUp(z, 32);
        });
}
constexpr int firstCut = 5, lastCut = 6;
void early() {
    memset(w1, 0, sizeof w1);
    // The root and the first transition still use their own width.
    for (int a = 0; a < 3; ++a) {
        int u = 16 << a;
        for (int l = 1; l <= q; ++l) {
            double mass = weights[a] * chooseN[q][l] * ipow(u - 1, q - l) / ipow(u, q);
            for (int k = 0; k <= l; ++k)
                for (int n = 0; n <= min(25, q - l); ++n) {
                    double v = mass * chooseN[q - l][n] * ipow(double(u) / (u - 1), n);
                    for (int j = 0; j <= k + n; ++j)
                        for (int f = 0; f <= min(l - k, 1); ++f)
                            for (int h = 0; h <= min(k + n - j, 1); ++h)
                                w1[j][k+n-j][l-k][0][h][f][0] +=
                                    v * base[l][k][f] * lane[a][k+n][n][0][j][h];
                }
        }
    }
    roundState(w1);
    for (int s = 2; s <= 6; ++s) {
        double rate = s == 2 ? 16./15 : s == 3 ? 31./30 : s == 4 ? 481./480 : 1;
        for (int c = 0; c <= q; ++c)
            for (int h = 0; h <= min(c, 1); ++h)
                for (int F = 0; F <= q-c; ++F)
                    coeff[c][h][F] = expandAge(c, h, F, rate);
        auto &out = s % 2 ? w1 : w0;
        memset(out, 0, sizeof out);
        states(s % 2 ? w0 : w1, [&](int k,int i,int g,int c,int f,int m,int h,double z) {
            int F = q-k-i-g-c;
            for (int r = 0; r <= m; ++r)
                for (int p = 0; p <= g-m; ++p) {
                    int t = r+p;
                    double w = z * ldexp(chooseN[g-m][p], 2*r+p);
                    for (int e = 0; e <= min(25-t, c+F); ++e) {
                        int n = t+e, K = k+n;
                        double v = w * coeff[c][h][F][e];
                        for (int j = 0; j <= K; ++j)
                            for (int b = 0; b <= min(K-j, 1); ++b)
                                out[j][K-j][i][g-t][b][f][m-r] += v * A[K][n][t][j][0][b];
                    }
                }
        });
        roundState(out);
    }
}

// k, i, mark at i, total picked among older positions
static Row mixed[D][D][2];
// K, n, total picked after step seven, surviving age-one count
static Poly pool[D][D];
void combine() {
    memset(mixed, 0, sizeof mixed);
    memset(pool, 0, sizeof pool);
    for (int c = 0; c <= q; ++c)
        for (int h = 0; h <= min(c, 2); ++h)
            for (int F = 0; F <= q-c; ++F)
                coeff[c][h][F] = expandAge(c, h, F, 1);
    states(w0, [&](int k,int i,int g,int c,int f,int m,int h,double z) {
        auto &a = coeff[g+c][m+h][q-k-i-g-c];
        for (int r = 0; r <= q-k-i; ++r)
            mixed[k][i][f][r] += z * a[r];
    });
    for (int k = 0; k <= q; ++k)
        for (int i = 0; i <= q-k; ++i)
            for (int f = 0; f <= min(i, 1); ++f)
                for (int r = 0; r <= q-k-i; ++r)
                    for (int n = 0; n <= min(25, r); ++n) {
                        double w = mixed[k][i][f][r] * chooseN[r][n];
                        for (int l = 0; l <= i; ++l)
                            pool[k+n][n][r-n+i-l][l] += w * coeff[i][f][0][i-l];
                    }
}

static Cube rearPeak[2];
static Fees large;
void largeFee(int K) {
    large = {};
    for (int high = 0; high <= int(q >= 13); ++high) {
        Poly peak{};
        for (int m = 1; m < 16; ++m)
            for (int a = 0; a <= q-K; ++a)
                for (int h = 0; h <= a; ++h)
                    peak[a][h] = max(peak[a][h], front[high][K][m][a][h]);
        for (int p = 0; p <= q-K; ++p)
            for (int s = 0; s <= K; ++s)
                for (int d = 0; d <= p; ++d) {
                    int e = s+p-d;
                    Row left{};
                    for (int r = 0; r <= p-d; ++r)
                        if (int(d+r > 12 || e > 12) == high)
                            for (int t = 0; t <= d; ++t)
                                left[t] += peak[d+r][t+r] * chooseN[t+r][r] * fall(p-d,r);
                    for (int t = 0; t <= d; ++t)
                        for (int u = 0; u <= e; ++u)
                            large.f[s][p][t+u] += ldexp(fact[p], -11*p) * left[t]
                                                   * rearPeak[high][e][s][u];
                }
    }
}

Pair price() {
    menus();
    early();
    combine();
    memset(rearPeak, 0, sizeof rearPeak);
    for (int high = 0; high <= int(q >= 13); ++high)
        for (int v = 0; v < 16; ++v)
            for (int h = 0; h <= q; ++h) {
                const auto &src = rear[high][key(v, capKey(h))];
                for (int e = 0; e <= q; ++e)
                    for (int s = 0; s <= e; ++s)
                        for (int y = 0; y <= e; ++y) {
                            double &a = rearPeak[high][e][s][y];
                            a = max(a, src[e][s][y]);
                        }
            }
    Pair result{};
    for (int K = 0; K <= q; ++K) {
        largeFee(K);
        if (K < firstCut) {
            makeFees(K, true);
            makeFees(K, false);
        }
        if (dump)
            for (int m = 0; m < (K < firstCut ? 16 : 1); ++m)
                for (int v = 0; v < (m ? 16 : 1); ++v)
                    for (int a = 0; a <= (v == 4 || v == 8 ? min(5,q) : 0); ++a) {
                        int u = key(v,a);
                        for (int s = 0; s <= K; ++s)
                            for (int p = 0; p <= q-K; ++p) {
                                fprintf(dump, "F %d %d %d %d %d", K,m,u,s,p);
                                for (int y = 0; y <= s+p; ++y) {
                                    auto &x = (m ? fee[m][u] : large).f[s][p][y];
                                    int shift = 64 + 8*y + 5*s + 2*p;
                                    x = roundUp(x, shift);
                                    digit(x, shift);
                                }
                                fputc('\n', dump);
                            }
                    }
        for (int j = 0; j <= K; ++j) {
            // Index 0 sums the nonempty first masks for the coarse region.
            Poly left[16]{};
            for (int n = 0; n <= min(25, K); ++n)
                for (int m = 1; m < 16; ++m) {
                    double w = 0;
                    for (int t = 0; t <= n; ++t) {
                        auto a = A[K][n][t][j][m];
                        w = max(w, a[0]+a[1]);
                    }
                    for (int d = 0; d <= q-K; ++d)
                        for (int l = 0; l <= q-K-d; ++l) {
                            double x = w * pool[K][n][d][l];
                            if (K < firstCut)
                                left[m][d][l] += x;
                            left[0][d][l] += x;
                        }
                }
            if (dump)
                for (int m = 0; m < (K < firstCut ? 16 : 1); ++m)
                    for (int d = 0; d <= q-K; ++d) {
                        fprintf(dump, "U %d %d %d %d", K,j,m,d);
                        for (int l = 0; l <= q-K-d; ++l) {
                            auto &x = left[m][d][l];
                            x = roundUp(x, 32);
                            digit(x, 32);
                        }
                        fputc('\n', dump);
                    }
            for (int b = 0; b <= min(25, q-K); ++b) {
                int h = j+b;
                bool coarse = K >= firstCut || h >= lastCut;
                // Index 16 sums all second masks. Bucket 6 is the pulse.
                double right[17][7]{};
                for (int v = 0; v < 16; ++v)
                    for (int c = 0; c <= min(6, h); ++c) {
                        for (int t = 0; t <= b; ++t)
                            right[v][c] = max(right[v][c], B[h][b][t][c][v]);
                        right[16][c] += right[v][c];
                    }
                for (int m = coarse ? 0 : 1; m < (coarse ? 1 : 16); ++m)
                    for (int v = coarse ? 16 : 0; v < (coarse ? 17 : 16); ++v) {
                        const auto &cost = coarse ? large : fee[m][key(v,capKey(h))];
                        for (int d = b; d <= q-K; ++d) {
                            int p = d-b, L = q-K-d;
                            for (int s = 0; s <= K-j; ++s) {
                                auto &f = cost.f[s][p];
                                double z = 0;
                                for (int l = 0; l <= L; ++l) {
                                    if (!left[m][d][l])
                                        continue;
                                    double w = right[v][6] * f[0];
                                    for (int c = 0; c <= min(h, 5); ++c)
                                        if (right[v][c]) {
                                            auto &a = thermal[c][L-l][h-c][K-j-s+l];
                                            double x = 0;
                                            for (int y = 0; y <= s+p; ++y)
                                                x += f[y] * a[y].warm;
                                            w += right[v][c] * x;
                                        }
                                    z += left[m][d][l] * w;
                                }
                                result[coarse] += z * chooseN[d][b] * fall(K-j,s);
                            }
                        }
                    }
            }
        }
    }
    return result;
}
} // namespace grouped

int main(int argc, char **argv) {
    if (argc != 2 && (argc != 3 || string(argv[2]) != "--grid"))
        return 2;
    mode = FE_UPWARD;
    if (fesetround(mode))
        return 3;
    volatile double one = 1, epsilon = 0x1p-54;
    assert(one + epsilon > 1);
    volatile double normal = numeric_limits<double>::min();
    assert(normal * .5 == 0x1p-1023);
    load(argv[1]);
    if (argc == 3)
        grouped::grids();
    signals();
    ifstream in(string(argv[1]) + "/menus");
    for (int n = 3; n <= 28; ++n) {
        in >> q;
        assert(in && q == n);
        readMenu(in);
        if (argc == 3) {
            grouped::dump = stdout;
            grouped::header();
        }
        auto z = grouped::price();
        assert(isfinite(z[0] + z[1]));
        printf("%d %a %a %a\n", q, z[0], z[1], z[0]+z[1]);
        if (fflush(stdout) || ferror(stdout))
            return 4;
    }
}
