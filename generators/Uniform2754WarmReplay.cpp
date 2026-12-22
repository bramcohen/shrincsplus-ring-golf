#include <array>
#include <cassert>
#include <ctime>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z = mpz_class;
constexpr int n = 28;
using Row = array<Z, n + 1>;
using Table = array<Row, n + 1>;
using Grid = map<int, Table>;
Z D;
Row fact, fac, R;
Z advanceRank(const Z &a, int x, int y, int w) {
  Z r = a * y;
  r <<= w;
  mpz_addmul_ui(r.get_mpz_t(), a.get_mpz_t(), x);
  return r;
}
void low(Z &x, int width) {
  mpz_tdiv_r_2exp(x.get_mpz_t(), x.get_mpz_t(), width);
}
void add(Z &x, const Z &a, const Z &b) {
  mpz_addmul(x.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
}
double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
// The base is 2^w. A stride of 29 keeps the central coefficient at
// offset 28 separate from all other differences of indices in [0,28].
// All three factors use exponential series scaled by D = 28!.
Grid run(const Grid &t, int A, int w, int C, const string &dir) {
  int l = 29 * w, limit = l * 29;
  map<int, Z> T, E;
  for (auto &[v, table] : t) {
    Z z;
    for (int j = 0; j <= n; j++)
      for (int i = 0; i + j <= n; i++)
        z += (fac[j] * table[i][j]) << ((n - i) * w + l * j);
    T.emplace(v, std::move(z));
  }
  for (int a = 0; a <= 3; a++)
    for (int b = a; b <= 3; b++) {
      int ix = 10 * min(a, 2) + min(b, 2);
      if (A == 56)
        T[10 * a + b] = T.at(ix);
    }
  // For each pattern compute the rank polynomials once for all source cuts.
  int pcount;
  cin >> pcount;
  map<int, Row> outputs, local;
  int part = 0;
  cerr << A << " patterns " << pcount << " at " << cpu() << endl;
  double totalK = 0, totalM = 0;
  for (int p = 0; p < pcount; p++) {
    double start = cpu();
    int na, nr;
    cin >> na >> nr;
    int boundary = 0;
    if (!dir.empty())
      cin >> boundary;
    Table K;
    for (int j = 0; j < na; j++) {
      int a, b, x, y, weight;
      cin >> a >> b >> x >> y >> weight;
      Z base = weight;
      for (int c = 0; c < C && base != 0; c++) {
        Z r = base;
        for (int f = 0; f + c <= n && r != 0; f++) {
          K[c][f] += r;
          if (f + c < n)
            r = advanceRank(r, x, y, w);
        }
        base = advanceRank(base, a, b, w);
      }
    }
    Row encoded;
    for (int c = 0; c < C; c++)
      for (int f = 0; f <= n - c; f++)
        encoded[c] += (K[c][f] * fac[f] * R[n - c - f]) << (l * f);
    totalK += cpu() - start;
    for (int r = 0; r < nr; r++) {
      double before = cpu();
      int v, len;
      cin >> v >> len;
      // Each column combines shifted copies of the input series.
      map<int, Z> msg;
      for (int j = 0; j < len; j++) {
        int u, d, m;
        cin >> u >> d >> m;
        if (!E.count(d)) {
          Z a = 1, e = 0;
          for (int g = 0; g <= n; g++) {
            e += (fac[g] * a) << (l * g);
            a *= A - d;
          }
          E.emplace(d, std::move(e));
        }
        msg[u] += m * E.at(d);
      }
      Z M = 0;
      for (auto &[u, e] : msg)
        add(M, T.at(u), e);
      low(M, limit);
      totalM += cpu() - before;
      auto &dst = outputs[v];
      for (int c = 0; c < C; c++)
        if (encoded[c] != 0) {
          Z x = M;
          low(x, l * (29 - c));
          if (dir.empty()) {
            add(dst[c], x, encoded[c]);
          } else {
            Z term = x * encoded[c];
            local[v][c] += term;
            dst[c] += term;
          }
          low(dst[c], l * (29 - c));
        }
    }
    assert(cin);
    // Each file proposes one residue per column for one source cut.
    // Lean checks these independently against the signed messages.
    if (boundary) {
      for (auto &[idx, rs] : local) {
        ofstream out(dir + "/" + to_string(A) + "-" + to_string(part) + "-" +
                     to_string(idx));
        for (int c = 0; c < C; c++) {
          mpz_fdiv_r_2exp(rs[c].get_mpz_t(), rs[c].get_mpz_t(), l * (29 - c));
          out << rs[c].get_str(16) << "\n";
        }
        out.close();
        assert(out);
      }
      local.clear();
      part++;
    }
    if (p % 50 == 0 || p == pcount - 1)
      cerr << A << " " << p << " K " << totalK << " M " << totalM << " cpu "
           << cpu() << endl;
  }
  // Decode only the central coefficients after cancellation.
  Grid result;
  for (auto &[v, rs] : outputs)
    for (int c = 0; c < C; c++)
      for (int h = 0; h <= n - c; h++) {
        Z base = Z(1) << w;
        Z z = (rs[c] >> (n * w + h * l)) % (base);
        if (z < 0)
          z += base;
        if (z >= base / 2)
          z -= base;
        Z div = D * D * fac[h];
        assert(z % div == 0);
        result[v][c][h] = z / div;
      }
  return result;
}
int main(int argc, char **argv) {
  const string dir = argc == 2 ? argv[1] : "";
  fact[0] = R[0] = 1;
  for (int i = 1; i <= n; i++) {
    fact[i] = fact[i - 1] * i;
    R[i] = R[i - 1] * 32400;
  }
  D = fact[n];
  for (int i = 0; i <= n; i++)
    fac[i] = D / fact[i];
  Grid guard;
  for (int k = 0; k < 9; k++) {
    int a, b;
    cin >> a >> b;
    for (int c = 0; c <= n; c++)
      for (int h = 0; h <= n - c; h++)
        cin >> guard[10 * a + b][c][h];
  }
  auto late = run(guard, 56, 1280, 29, dir);
  for (auto &[u, tab] : late)
    for (int c = 0; c <= n; c++)
      for (int h = 0; h <= n - c; h++)
        cout << u << " " << c << " " << h << " " << tab[c][h] << "\n";
  cout.flush();
  auto early = run(late, 179, 2048, 6, dir);
  for (int c = 0; c < 6; c++)
    for (int h = 0; h <= n - c; h++)
      cout << 99 << " " << c << " " << h << " " << early.at(0)[c][h] << "\n";
}
