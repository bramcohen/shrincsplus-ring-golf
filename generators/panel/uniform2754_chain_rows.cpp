#include <array>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <map>
using namespace std;
using Z = mpz_class;
constexpr int M = 8, L = 192;
using V = array<int, 9>;
using Poly = array<array<Z, M + 1>, M + 1>;
Poly sums[2][M + 1][M + 1][M + 1];
void mul(Poly &p, int n, const int *v) {
  for (int a = n + 1; a >= 0; a--)
    for (int b = n + 1 - a; b >= 0; b--) {
      auto &x = p[a][b];
      x *= v[2];
      if (a)
        mpz_addmul_ui(x.get_mpz_t(), p[a - 1][b].get_mpz_t(), v[0]);
      if (b)
        mpz_addmul_ui(x.get_mpz_t(), p[a][b - 1].get_mpz_t(), v[1]);
    }
}
int main() {
  for (int h : {0,  8,  16, 24, 32, 33, 34, 35, 36, 37,
                38, 39, 40, 41, 42, 43, 44, 45, 46, 47}) {
    int N;
    for (int mask = 0; mask < 16; mask += 2) {
      int u, m, n;
      cin >> u >> N >> m >> n;
      assert(cin && h == u && m == mask);
      map<V, Z> grouped;
      while (n--) {
        V v;
        for (auto &x : v)
          cin >> x;
        Z w = 0;
        for (int d = 0; d < 12; d++) {
          long x;
          cin >> x;
          w += Z(x) << (L * d);
        }
        grouped[v] += w;
      }
      for (auto &[v, w] : grouped)
        if (w != 0) {
          Poly base{};
          base[0][0] = __builtin_popcount(mask) % 2 ? -w : w;
          for (int k = 0; k <= M; k++) {
            Poly p = base;
            for (int t = 0; k + t <= M; t++) {
              if (h % 8 && k + t == M)
                break;
              Poly q = p;
              for (int l = 0; l <= (h % 8 ? M - k - t : 0); l++) {
                if ((l || h % 8 == 0) && (!mask || (k && (t + l))))
                  for (int a = 0; a <= k + t + l; a++)
                    for (int b = 0; a + b <= k + t + l; b++) {
                      if (!mask)
                        sums[0][k][t][l][a][b] += q[a][b];
                      if (k && k + t + l > a + b)
                        sums[1][k][t][l][a][b] += q[a][b];
                    }
                if (h % 8 && k + t + l < M)
                  mul(q, k + t + l, v.data() + 6);
              }
              if (k + t < M)
                mul(p, k + t, v.data() + 3);
            }
            if (k < M)
              mul(base, k, v.data());
          }
        }
    }
    for (int k = 0; k <= M; k++)
      for (int t = 0; k + t <= M; t++)
        for (int l = 0; l <= M - k - t; l++)
          for (int a = 0; a <= k + t + l; a++)
            for (int b = 0; a + b <= k + t + l; b++) {
              auto &x = sums[0][k][t][l][a][b], &y = sums[1][k][t][l][a][b];
              if (x == 0) {
                assert(y == 0);
                continue;
              }
              Z all = 0, flat = 0;
              array<Z, 12> z;
              for (auto &v : z) {
                Z r;
                mpz_fdiv_r_2exp(r.get_mpz_t(), x.get_mpz_t(), L);
                x >>= L;
                mpz_fdiv_r_2exp(v.get_mpz_t(), y.get_mpz_t(), L);
                y >>= L;
                assert(v <= r);
                flat += r - v;
                all += r;
              }
              assert(x == 0 && y == 0 && all % 2048 == 0);
              cout << h << ' ' << k << ' ' << t << ' ' << l << ' ' << a << ' '
                   << b << ' ' << all / 2048 << ' ' << flat;
              for (auto &v : z)
                cout << ' ' << v;
              cout << '\n';
            }
  }
}
