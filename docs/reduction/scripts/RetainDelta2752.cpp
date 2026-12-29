// Same-state difference. Single-threaded binary64 numerical replay.
#include <cfenv>
#include <cstring>
#include <limits>
#include <type_traits>
#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int D = 29;
int q;
int mode;
double bound(double x) {
    assert(x >= 0 && isfinite(x));
    if (!x || mode == FE_TONEAREST)
        return x;
    return nextafter(x, mode == FE_UPWARD ? numeric_limits<double>::infinity() : 0.);
}
double ipow(double x, int n) {
    double y = 1;
    for (int j = 0; j < n; j++)
        y *= x;
    return y;
}
double weights[3], chooseN[D][D], fact[D], inv[D];
double fall(int a, int b) { return chooseN[a][b] * fact[b]; }
using Row = array<double, D>;
using Poly = array<Row, D>;
using Cube = array<Poly, D>;
struct Ticket {
    int h;
    double a, b, c, d;
    string rule;
};
struct Slot {
    int cap[D];
    vector<Ticket> fs;
};
Slot slots[12][2];
void readMenu(istream &in) {
    for (double &x : weights) {
        in >> x;
        x = bound(x);
    }
    for (int i = 0; i < 12; i++)
        if (i != 4)
            for (int u = 0; u <= int(i < 4); u++) {
                auto &z = slots[i][u];
                for (int l = 0; l <= q; l++)
                    in >> z.cap[l];
                int n;
                in >> n;
                z.fs.resize(n);
                for (auto &w : z.fs)
                    in >> w.h >> w.a >> w.b >> w.c >> w.d >> w.rule;
            }
    assert(in);
}
struct Term {
    int n, s, h;
    double v;
};
using Terms = vector<Term>;
Terms unit = {{0, 0, 0, 1}}, zero;
void add(Cube &a, const Terms &b, double t = 1) {
    for (auto [n, s, h, x] : b)
        a[n][s][h] += x * t;
}
Terms extract(Cube &a) {
    Terms z;
    for (int n = 0; n <= q; n++)
        for (int s = 0; s <= n; s++)
            for (int h = 0; h <= n; h++)
                if (a[n][s][h])
                    z.push_back({n, s, h, a[n][s][h]});
    return z;
}
void push(Cube &z, const Terms &x, const Ticket &f, int pad, bool fresh, double t) {
    for (auto [n, s, h, v] : x)
        if (n < q) {
            auto &w = z[n + 1];
            int r = (fresh && n == 0) ? 12 : pad;
            double y = v * t / 1024;
            w[s][h] += y * max(f.a, r * f.b);
            w[s][h + 1] += y * f.b;
            if (f.c || f.d) {
                w[s + 1][h] += y * max(f.c, r * f.d) / 2048;
                w[s + 1][h + 1] += y * f.d / 2048;
            }
        }
}
struct Cook {
    const Slot &slot;
    int pad;
    bool fresh;
    map<pair<int, int>, Terms> memo;
    const Terms &visit(int i, int r) {
        if (r <= 0)
            return unit;
        if (i < 0)
            return zero;
        const auto &f = slot.fs[i];
        int action = f.rule.at(r - 1) - '0';
        if (!action)
            return unit;
        auto [it, ok] = memo.try_emplace({i, r});
        if (!ok)
            return it->second;
        auto a = new Cube{};
        if (action == 1) {
            for (int j = 0; j <= i; j++) {
                auto &g = slot.fs[j];
                double t = (((1LL << 32) * min(r, g.h) + r - 1) / r) * 0x1p-32;
                push(*a, visit(i, r - g.h), g, pad, fresh, t);
            }
        } else {
            assert(action == 2);
            Terms t;
            for (int m = min(q, (r + f.h - 1) / f.h); m >= 0; m--) {
                push(*a, t, f, pad, fresh, 1);
                add(*a, visit(i - 1, r - m * f.h), inv[m]);
                if (m) {
                    t = extract(*a);
                    *a = {};
                }
            }
        }
        it->second = extract(*a);
        delete a;
        return it->second;
    }
    const Terms &get(int k) { return visit(int(slot.fs.size()) - 1, slot.cap[k]); }
};
Terms multiply(const Terms &a, const Terms &b, int fresh = -1) {
    Cube z{};
    for (auto [l, t, i, y] : b)
        if (fresh < 0 || int(l == 0) == fresh)
            for (auto [n, s, h, x] : a) {
                if (l + n > q)
                    break;
                z[l + n][t + s][i + h] += y * x;
            }
    return extract(z);
}
int countBits(int m) { return __builtin_popcount(m); }
int group(int v, int n) {
    if (v != 4 && v != 8)
        return countBits(v);
    return 5 + countBits(n <= 5 ? n : n == 10 ? 6 : 7) + (v == 8);
}
int key(int v, int n) { return v != 4 && v != 8 ? v : (v == 4 ? 16 : 28) + n; }
Poly front[2][D][16];
Cube rear[2][40];
void menus() {
    for (int high = 0; high <= int(q >= 13); high++) {
        int pad = high ? max(104, 32 + 6 * (q - 1)) : 170;
        Terms early[4];
        for (int i = 1; i < 4; i++)
            early[i] = Cook{slots[4 + i][0], pad, false}.get(q);
        for (int d = 0; d < 4; d++) {
            Cook near{slots[d][0], pad, false}, far{slots[d][1], pad, false};
            for (int k = 0; k <= q; k++) {
                Cube tmp{};
                add(tmp, near.get(k));
                push(tmp, far.get(k), {0, 1024, 2, 0, 0, ""}, pad, false, 1);
                auto a = extract(tmp);
                for (int m = 1; m < 16; m++)
                    if (__builtin_ctz(m) == d) {
                        auto b = a;
                        for (int i = d + 1; i < 4; i++)
                            if (m >> i & 1)
                                b = multiply(b, early[i]);
                        auto &z = front[high][k][m];
                        z = {};
                        for (auto [n, s, h, x] : b) {
                            assert(!s);
                            z[n][h] = x;
                        }
                    }
            }
        }
        if (high)
            for (int k = 0; k <= q; k++) {
                Poly peak[5]{};
                for (int m = 1; m < 16; m++)
                    for (int n = 0; n <= q; n++)
                        for (int h = 0; h <= n; h++) {
                            auto &z = peak[countBits(m)][n][h];
                            z = max(z, front[high][k][m][n][h]);
                        }
                for (int m = 1; m < 16; m++)
                    front[high][k][m] = peak[countBits(m)];
            }
        if (!high)
            pad = 104;
        Terms suffix[4][2];
        for (int i = 0; i < 4; i++)
            for (int f = 0; f < 2; f++) {
                Cook z{slots[8 + i][0], pad, bool(f)};
                suffix[i][f] = z.get(q);
                if (i >= 2 && f)
                    for (int n = 0; n <= min(11, q); n++) {
                        auto &a = rear[high][key(1 << i, n)];
                        a = {};
                        add(a, z.get(n));
                    }
            }
        for (int v = 0; v < 16; v++)
            if (v != 4 && v != 8) {
                Terms a = unit;
                for (int i = 3; i >= 0; i--)
                    if (v >> i & 1) {
                        Cube z{};
                        for (int f = 0; f < 2; f++)
                            add(z, multiply(suffix[i][f], a, f));
                        a = extract(z);
                    }
                auto &z = rear[high][v];
                z = {};
                add(z, a);
            }
        if (q >= 13) {
            vector<Cube> peak(10);
            for (int pass = 0; pass < 2; pass++)
                for (int v = 0; v < 16; v++)
                    for (int n : {0, 1, 2, 3, 4, 5, 10, 11}) {
                        if (n && v != 4 && v != 8)
                            continue;
                        auto &z = rear[high][key(v, n)];
                        auto &a = peak[group(v, n)];
                        for (int e = 0; e <= q; e++)
                            for (int s = high ? 0 : 4; s <= e; s++)
                                for (int y = 0; y <= e; y++) {
                                    if (pass)
                                        z[e][s][y] = a[e][s][y];
                                    else
                                        a[e][s][y] = max(a[e][s][y], z[e][s][y]);
                                }
                    }
        }
    }
}
using Mask = array<double, 16>;
using Pair = array<double, 2>;
Pair base[D][D], lane[3][D][D][D][D];
array<Pair, 16> A[D][D][D][D];
Mask B[D][D][D][D];
double init[7][D];
void load(string path) {
    auto binary = [&](string file, auto &x) {
        ifstream f(path + "/" + file, ios::binary);
        f.read(reinterpret_cast<char *>(&x), sizeof x);
        assert(f && f.peek() == EOF);
        auto apply = [](auto &self, auto &a) -> void {
            if constexpr (is_same_v<decay_t<decltype(a)>, double>)
                a = bound(a);
            else
                for (auto &y : a)
                    self(self, y);
        };
        apply(apply, x);
    };
    binary("a0", base);
    binary("a4", A);
    binary("last", B);
    for (int u = 0; u < 3; u++)
        binary("a" + to_string(u + 1), lane[u]);
    ifstream in(path + "/table");
    for (auto &r : init)
        for (auto &x : r) {
            in >> x;
            x = bound(x);
        }
    for (int n = 0; n < D; n++) {
        in >> inv[n];
        inv[n] = bound(inv[n]);
        fact[n] = n ? fact[n - 1] * n : 1;
        chooseN[n][0] = 1;
        for (int i = 1; i <= n; i++)
            chooseN[n][i] = chooseN[n - 1][i] + chooseN[n - 1][i - 1];
    }
    assert(in);
    for (int l = 0; l < D; l++)
        for (int n = 0; n <= l; n++)
            for (int t = 0; t <= n; t++) {
                for (int c = 7; c <= l; c++)
                    for (int v = 0; v < 16; v++)
                        B[l][n][t][6][v] += B[l][n][t][c][v];
            }
}
using State = double[D][D][D][D][2][2][2];
State w0, w1, merged;
Row expandAge(int a, int f, int free, double rate) {
    Row x{};
    x[0] = 1;
    for (int i = 0; i < a + free; i++) {
        double u = i < f ? 4 : i < a ? 2 : rate;
        for (int j = i; j >= 0; j--)
            x[j + 1] += u * x[j];
    }
    return x;
}
using Ages = Row[D][3][D];
Ages coeff;
template <class F> void states(const State &w, F f) {
    for (int k = 0; k <= q; k++)
        for (int i = 0; i <= q - k; i++)
            for (int g = 0; g <= q - k - i; g++)
                for (int c = 0; c <= q - k - i - g; c++)
                    for (int a = 0; a <= min(i, 1); a++)
                        for (int m = 0; m <= min(g, 1); m++)
                            for (int h = 0; h <= min(1, c); h++) {
                                double v = w[k][i][g][c][a][m][h];
                                if (v)
                                    f(k, i, g, c, a, m, h, v);
                            }
}
void prefix() {
    for (int g = 0; g <= q; g++)
        for (int h = 0; h <= min(2, g); h++)
            for (int old = 0; old <= q - g; old++)
                coeff[g][h][old] = expandAge(g, h, old, 1);
    memset(merged, 0, sizeof merged);
    for (int uidx = 0; uidx < 3; uidx++) {
        int u = 16 << uidx;
        memset(w0, 0, sizeof w0);
        for (int l = 1; l <= q; l++) {
            double f = weights[uidx] * chooseN[q][l] * ipow(u - 1, q - l) / ipow(u, q);
            for (int j = 0; j <= l; j++)
                for (int tag = 0; tag < 2; tag++)
                    w0[j][l - j][0][0][tag][0][0] = f * base[l][j][tag];
        }
        for (int step = 1; step <= 6; step++) {
            auto &w = (step & 1) ? w0 : w1;
            auto &out = step == 6 ? merged : (step & 1) ? w1 : w0;
            if (step != 6)
                memset(out, 0, sizeof w1);
            double rate = step <= 2   ? double(u) / (u - 1)
                          : step == 3 ? (2. * u - 1) / (2 * u - 2)
                          : step == 4 ? (32. * u - 31) / (32 * u - 32)
                                      : 1;
            static Ages table;
            for (int c = 0; c <= q; c++)
                for (int h = 0; h <= min(c, 1); h++)
                    for (int r = 0; r <= q - c; r++)
                        table[c][h][r] = expandAge(c, h, r, rate);
            states(w, [&](int k, int i, int g, int c, int a, int m, int h, double z) {
                int free = q - k - i - g - c;
                auto &v = table[c][h][free];
                for (int r = 0; r <= m; r++)
                    for (int p = 0; p <= g - m; p++) {
                        int t = p + r;
                        double start = z * chooseN[g - m][p] * ldexp(1., p + 2 * r);
                        for (int e = 0; e <= min(c + free, 25 - t); e++) {
                            int n = e + t, l = k + n;
                            double mass = start * v[e];
                            for (int j = 0; j <= l; j++) {
                                auto &row = step == 1 ? lane[uidx][l][n][t][j] : A[l][n][t][j][0];
                                auto &dst = out[j][l - j][i][g - t];
                                dst[0][a][m - r] += mass * row[0];
                                if (j != l)
                                    dst[1][a][m - r] += mass * row[1];
                            }
                        }
                    }
            });
        }
    }
}

// Older positions after the first scan. Only g survivors still have
// age three. The c survivors now activate at the ordinary unit rate.
const Poly &older(int N, int g, int m, int c, int h) {
    static map<array<int, 5>, Poly> memo;
    auto [it, ok] = memo.try_emplace(array<int, 5>{N, g, m, c, h});
    auto &z = it->second;
    if (ok)
        for (int r = 0; r <= m; r++)
            for (int u = 0; u <= g - m; u++) {
                double scale = chooseN[g - m][u] * ldexp(1., u + 2 * r);
                for (int a = 0; a <= N - g; a++) {
                    int b = r + u + a;
                    int y = min(N - b, g - r - u + c);
                    int l = min(y, m - r + h);
                    auto &w = coeff[y][l][N - b - y];
                    for (int p = 0; p <= N - b; p++)
                        z[b][p] += scale * chooseN[N - g][a] * w[p];
                }
            }
    return z;
}

// G indexed by (k,n,t,i,b,p,a), with b and p restricted to older picks.
static vector<vector<Pair>> G[D][D][D];
void stage7(bool both) {
    for (int k = 0; k <= q; k++)
        for (int n = 0; n <= min(25, k); n++)
            for (int t = 0; t <= n; t++) {
                auto &z = G[k][n][t];
                z.resize(q - k + 1);
                for (int i = 0; i <= q - k; i++) {
                    int N = q - k - i;
                    z[i].assign((N + 1) * (N + 1), Pair{});
                }
            }
    states(merged, [&](int k0, int i, int g, int c, int a, int m, int h, double z) {
        int free = q - k0 - i - g - c;
        for (int r = 0; r <= m; r++)
            for (int p = 0; p <= g - m; p++) {
                int t = p + r;
                double u = z * chooseN[g - m][p] * ldexp(1., p + 2 * r);
                for (int x = 0; x <= h; x++)
                    for (int y = 0; y <= c - h; y++) {
                        double w = u * chooseN[c - h][y] * ldexp(1., y + 2 * x);
                        for (int e = 0; e <= min(free, 25 - t - x - y); e++) {
                            int n = e + t + x + y, k = k0 + n, N = q - k - i;
                            double mass = w * chooseN[free][e];
                            auto &row = G[k][n][t][i];
                            auto &tab =
                                older(N, g - t, m - r, both ? c - x - y : 0, both ? h - x : 0);
                            for (int b = 0; b <= N; b++)
                                for (int d = 0; d <= N - b; d++)
                                    row[b * (N + 1) + d][a] += mass * tab[b][d];
                        }
                    }
            }
    });
}

using Masks = array<Mask, D>;
static Masks Y[D][D][D]; // b,p,lag,t8,m
void stage8(int k, int j, bool both) {
    int N = q - k;
    static Mask T[D][D][D][2];
    for (int i = 0; i <= N; i++)
        for (int b = 0; b <= N - i; b++)
            for (int p = 0; p <= N - i - b; p++)
                T[i][b][p][0] = T[i][b][p][1] = {};
    for (int n = 0; n <= min(25, k); n++)
        for (int t = 0; t <= n; t++) {
            Mask cost{};
            for (int m = 1; m < 16; m++)
                if (bool(m & 3) == both) {
                    auto x = A[k][n][t][j][m];
                    cost[m] = x[0] + x[1];
                }
            for (int i = 0; i <= N; i++)
                for (int b = 0; b <= N - i; b++)
                    for (int p = 0; p <= N - i - b; p++)
                        for (int a = 0; a <= min(i, 1); a++) {
                            double v = G[k][n][t][i][b * (N - i + 1) + p][a];
                            if (v)
                                for (int m = 1; m < 16; m++)
                                    T[i][b][p][a][m] += v * cost[m];
                        }
        }
    for (int b = 0; b <= min(25, N); b++)
        for (int p = 0; p <= N - b; p++)
            for (int l = 0; l <= N - b - p; l++)
                for (int t = 0; t <= b; t++)
                    Y[b][p][l][t] = {};
    for (int i = 0; i <= N; i++)
        for (int b = 0; b <= N - i; b++)
            for (int p = 0; p <= N - i - b; p++)
                for (int l = 0; l <= i; l++) {
                    Mask v{};
                    for (int a = 0; a <= min(i, 1); a++)
                        for (int m = 1; m < 16; m++)
                            v[m] += T[i][b][p][a][m] * coeff[i][a][0][i - l];
                    for (int t = 0; t <= min(25 - b, i - l); t++) {
                        auto &dst = Y[t + b][i - l - t + p][l][t];
                        double scale = chooseN[i - l][t];
                        for (int m = 1; m < 16; m++)
                            dst[m] += scale * v[m];
                    }
                }
}
struct Rate {
    double warm, delta;
};
// Index by final count, low, hot, medium and starting index.
static Rate thermal[7][D][D][D][D];
void signals() {
    for (int c = 0; c < 7; c++)
        for (int low = 0; low <= 28 - c; low++)
            for (int hot = 0; hot <= 28 - c - low; hot++)
                for (int med = 0; med <= 28 - c - low - hot; med++)
                    for (int y = 0; y <= 28 - c - low - hot - med; y++) {
                        auto &x = thermal[c][low][hot][med][y];
                        if (!low && !hot && !med) {
                            x = {init[c][y], 0};
                            continue;
                        }
                        auto *a =
                            thermal[c][low - (!hot && !med)][hot - (hot && !med)][med - (med > 0)];
                        auto u = a[y], v = a[y + 1];
                        x.warm = u.warm + (med ? 4 : hot ? 8 : 1) * v.warm / 2048;
                        x.delta = med ? u.delta + (8 * v.delta + 4 * v.warm) / 2048 : 0;
                    }
}
int capKey(int h) { return h <= 5 ? h : min({q, 11, h <= 10 ? 10 : h}); }
struct Fees {
    double f[D][D][D];
};
static Fees fee[16][40];
void makeFees(int k, bool both) {
    for (int m = 1; m < 16; m++)
        if (bool(m & 3) == both) {
            for (int v = 0; v < 16; v++)
                for (int x : {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}) {
                    if ((v != 4 && v != 8 && x) || x > q || (x > 5 && x < min(10, q)))
                        continue;
                    int key0 = key(v, x);
                    auto &z = fee[m][key0];
                    z = {};
                    for (int s = 0; s <= k; s++)
                        for (int p = 0; p <= q - k; p++) {
                            double scale = ldexp(fact[p], -11 * p);
                            for (int d = 0; d <= p; d++) {
                                int e = s + p - d;
                                for (int high = 0; high <= int(q >= 13); high++) {
                                    auto &tail = rear[high][key0][e][s];
                                    Row a{};
                                    for (int r = 0; r <= p - d; r++)
                                        if (int(d + r > 12 || e > 12) == high) {
                                            auto &first = front[high][k][m][d + r];
                                            double t = scale * fall(p - d, r);
                                            for (int i = 0; i <= d; i++)
                                                a[i] += t * chooseN[i + r][r] * first[i + r];
                                        }
                                    for (int i = 0; i <= d; i++)
                                        if (a[i])
                                            for (int h = 0; h <= e; h++)
                                                z.f[s][p][i + h] += a[i] * tail[h];
                                }
                            }
                        }
                }
        }
}
Rate sumBlock(int k, int j, bool both) {
    int N = q - k;
    Rate total{};
    for (int b = 0; b <= min(25, N); b++) {
        int h = j + b;
        for (int p = 0; p <= N - b; p++) {
            int L = N - b - p;
            for (int v = 0; v < 16; v++) {
                int n = key(v, capKey(h));
                Mask price[7][D]{};
                for (int l = 0; l <= L; l++)
                    for (int t = 0; t <= b; t++) {
                        auto &z = Y[b][p][l][t];
                        for (int c = 0; c <= min(5, h); c++) {
                            double w = B[h][b][t][c][v];
                            if (w)
                                for (int m = 1; m < 16; m++)
                                    price[c][l][m] += z[m] * w;
                        }
                    }
                // Pulse at c >= 6 contributes at y=0 only.
                for (int m = 1; m < 16; m++)
                    if (bool(m & 3) == both) {
                        double pulse = 0;
                        if (h >= 6)
                            for (int t = 0; t <= b; t++) {
                                double w = B[h][b][t][6][v];
                                if (w)
                                    for (int l = 0; l <= L; l++)
                                        pulse += w * Y[b][p][l][t][m];
                            }
                        for (int s = 0; s <= k - j; s++) {
                            const auto &f = fee[m][n].f[s][p];
                            Rate z{pulse * f[0], 0};
                            for (int c = 0; c <= min(5, h); c++)
                                for (int l = 0; l <= L; l++) {
                                    double w = price[c][l][m];
                                    if (!w)
                                        continue;
                                    auto *a = thermal[c][L - l][h - c][k - j - s + l];
                                    double u = 0, d = 0;
                                    for (int y = 0; y <= s + p; y++) {
                                        u += a[y].warm * f[y];
                                        d += a[y].delta * f[y];
                                    }
                                    z.warm += w * u;
                                    z.delta += w * d;
                                }
                            double r = fall(k - j, s);
                            total.warm += r * z.warm;
                            total.delta += r * z.delta;
                        }
                    }
            }
        }
    }
    return total;
}
Rate run() {
    menus();
    prefix();
    Rate out{};
    for (bool both : {true, false}) {
        stage7(both);
        for (int k = 0; k <= q; k++) {
            makeFees(k, both);
            for (int j = 0; j <= k; j++) {
                stage8(k, j, both);
                Rate z = sumBlock(k, j, both);
                out.warm += z.warm;
                out.delta += z.delta;
            }
        }
    }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    static_assert(numeric_limits<double>::is_iec559);
    mode = string(argv[4]) == "upper"   ? FE_UPWARD
           : string(argv[4]) == "lower" ? FE_DOWNWARD
                                        : FE_TONEAREST;
    if (mode == FE_TONEAREST)
        return 2;
    if (fesetround(mode))
        return 3;
    volatile double x = 1, tiny = 0x1p-54;
    assert((x + tiny > 1) == (mode == FE_UPWARD));
    volatile double smallest = numeric_limits<double>::min();
    assert(smallest * 0.5 == 0x1p-1023);
    string path = argv[1];
    load(path);
    signals();
    ifstream in(path + "/menus");
    if (!in)
        return 4;
    while (in >> q) {
        assert(3 <= q && q <= 28);
        readMenu(in);
        if (q < atoi(argv[2]) || q > atoi(argv[3]))
            continue;
        double start = clock();
        auto z = run();
        printf("%d %a %a %a %.3f\n", q, z.warm, z.delta, z.warm + z.delta,
               (clock() - start) / CLOCKS_PER_SEC);
        fflush(stdout);
    }
}
