// Propose rounded continuation prices and suffixes for the Lean census.
// Each input and proposed inequality is checked independently in Lean.
#include <map>
#include <algorithm>
#include <cassert>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = mpz_class;
struct Term {
  int o, s, t;
  Z v;
};
vector<Term> K[6][2][29][29][29], R[6][2][29][29];
int rad[6], n, u, extreme = 10, bins = 4, lim = 9, D = 5;
Z A[11][2][29][29], P[11][2][29][30], B[29][29], scale[11], factor[11][29][29];
int den[11], num[11];
using Map = unordered_map<int, Z>;
Map E[11], F[11];
unordered_map<long long, Z> cr[11];
Z power(int a, int d) {
  assert(d >= 0);
  Z v;
  mpz_ui_pow_ui(v.get_mpz_t(), a, d);
  return v;
}
int shift = 0;
Z up(Z v) {
  if (shift) {
    mpz_cdiv_q_2exp(v.get_mpz_t(), v.get_mpz_t(), shift);
    assert(mpz_sizeinbase(v.get_mpz_t(), 2) <= 288);
    v <<= shift;
  }
  return v;
}
Z rounded(const Z &v, int b) {
  Z w;
  mpz_cdiv_q(w.get_mpz_t(), v.get_mpz_t(), scale[b].get_mpz_t());
  return w + 12;
}
void addmul(Z &a, const Z &b, const Z &c) {
  mpz_addmul(a.get_mpz_t(), b.get_mpz_t(), c.get_mpz_t());
}
int bank(int b) {
  return !b ? 0 : b == 1 ? (u == 16 ? 1 : u == 32 ? 2 : 3) : b < 8 ? 4 : 5;
}
int key(int i, int k, int x, int y, int z, int t) {
  return ((((i * 32 + k) * 32 + x) * 32 + y) * 32 + z) * 32 + t;
}
void load(string path) {
  for (int j = 0; j <= 28; j++)
    for (int e = 0; e <= j; e++)
      mpz_bin_uiui(B[j][e].get_mpz_t(), j, e);
  for (int m = 0; m < 6; m++) {
    ifstream f(path + "/rates28b" + to_string(m));
    int b, k, e, l, i, o, t, rows = 0;
    while (f >> b >> rad[m] >> k >> e >> l >> i >> o >> t) {
      assert(m == b && k + e + l <= 28);
      rows++;
      for (int s = 0; s <= k + e + l; s++) {
        Z v;
        f >> v;
        assert(f && v >= 0);
        if (v > 0)
          K[m][i][k][e][l].push_back({o, s, t != 0, v});
      }
    }
    assert(f.eof() && rows == 53940);
    for (int i = 0; i < 2; i++)
      for (int k = 0; k <= 28; k++)
        for (int d = 0; d <= 28 - k; d++) {
          Z total;
          for (int e = 0; e <= d; e++)
            for (auto &t : K[m][i][k][e][d - e])
              total += t.v;
          if (m == 0 ? d == 0 : k + d <= 10)
            assert(mpz_sizeinbase(total.get_mpz_t(), 2) <= (m ? 204 : 350));
          Z v[2][29];
          for (int e = 0; e <= d; e++)
            for (auto &t : K[m][i][k][e][d - e])
              addmul(v[t.o][t.s], B[d][e], t.v);
          for (int o = 0; o <= 1; o++)
            for (int s = 0; s <= k + d; s++)
              if (v[o][s])
                R[m][i][k][d].push_back({o, s, 0, v[o][s]});
        }
  }
}
void terminal(string path) {
  for (auto &m : E)
    m.clear();
  for (auto &w : A)
    for (auto &x : w)
      for (auto &y : x)
        for (auto &a : y)
          a = -1;
  ifstream f(path + "/Uniform2754ChainOrderedProofNativeQ" + to_string(n) +
             (n < 9 ? "Rounded.csv" : "Joint.csv"));
  string s;
  getline(f, s);
  assert(f);
  while (getline(f, s)) {
    replace(s.begin(), s.end(), ',', ' ');
    istringstream h(s);
    int q, b, i, k, x, y, z, t, c;
    string kind;
    Z v;
    h >> q >> b >> i >> k >> x >> y >> z >> t >> kind >> c >> v;
    assert(h && q == n && b >= 8 && b <= 10 && v >= 0);
    if (kind == "kept")
      E[b][key(i, k, x, y, z, t)] += v;
    else {
      assert(kind == "other");
      auto &ref = A[b][i][k][x];
      if (ref < 0)
        ref = 0;
      ref += v;
    }
  }
  for (int b = 8; b <= 10; b++)
    for (int i = 0; i < 2; i++)
      for (int k = 0; k <= n; k++)
        for (int r = n - k; r >= 0; r--) {
          auto &a = A[b][i][k][r];
          if (a < 0) {
            assert(r < n - k);
            a = A[b][i][k][r + 1];
          }
        }
}
long long terms, ndots, rows, nends, nsat;
int peak = 0;
void pool(int b) {
  F[b].clear();
  cr[b].clear();
  int m = bank(b), a = 16 * rad[m];
  den[b] = b < 3    ? 4096 * (u - 1)
           : b == 3 ? 8192 * (u - 1)
           : b == 4 ? 131072 * (u - 1)
                    : 4096;
  num[b] = b == 0   ? 0
           : b < 3  ? u
           : b == 3 ? 2 * u - 1
           : b == 4 ? 32 * u - 31
                    : 1;
  scale[b] = power(den[b], n) * 4 * power(a, n + 1);
  for (int k = 0; k <= n; k++)
    for (int d = 0; d <= n - k; d++)
      factor[b][k][d] = power(den[b], n - d) * power(a, n - k - d);
  if (!b)
    return;
  ofstream tail;
  if (b < 10)
    tail.open("pages/t" + to_string(n) + "_" + to_string(u) + "_" + to_string(b));
  for (int i = 0; i < 2; i++)
    for (int k = 0; k <= n; k++) {
      int L = n - k;
      auto p = P[b][i][k];
      p[L + 1] = 0;
      if (b == 10) {
        p[0] = up(A[b][i][k][L] + 12);
        continue;
      }
      Z w[29];
      w[0] = 1;
      for (int t = 0; t < L; t++)
        for (int j = t; j >= 0; j--)
          w[j + 1] += w[j] * ((t < 2 ? 4 : 1) * (den[b] / 2048));
      for (int d = L; d >= 0; d--) {
        Z cost;
        for (auto &t : R[m][i][k][d])
          addmul(cost, t.v, P[b + 1][t.o][t.s][0]);
        p[d] = p[d + 1] + w[d] * cost * factor[b][k][d];
        nsat++;
      }
      Z head = p[0] >> shift;
      Z suffix = n < 11 || k > 10 ? Z(0) : Z(p[11-k] >> shift);
      tail << i << " " << k << " " << head << " " << suffix << "\n";
      p[0] = rounded(p[0], b);
      if (b >= 8)
        p[0] += A[b][i][k][L];
      p[0] = up(p[0]);
    }
  assert(b == 10 || tail.good());
}
const Z &roll(int b, int i, int k, int x, int y, int z, int tag, int age) {
  int L = n - k, r = x + y + z;
  assert(r <= L && b <= 10);
  if (b && k > extreme)
    return P[b][i][k][0];
  int code = key(i, k, x, y, z, tag) + age * (1 << 27);
  auto &tab = F[b];
  auto prev = tab.find(code);
  if (prev != tab.end())
    return prev->second;
  rows++;
  int m = bank(b), ty = tag / 3 % 3, tz = tag / 9, h = den[b] / 2048;
  Z invoice;
  if (b >= 8) {
    auto it = E[b].find(key(i, k, x, y, z, tag));
    if (age < 3 || it == E[b].end())
      invoice = A[b][i][k][r];
    else
      invoice = it->second;
    nends++;
    if (b == 10)
      return tab.emplace(code, up(invoice + 12)).first->second;
  }
  int top = b ? min(extreme - k, L - x) : 0;
  Z w[29][29];
  w[0][0] = 1;
  int used = 0;
  auto add = [&](int a, int c) {
    for (int d = min(used++, top - 1); d >= 0; d--)
      for (int e = 0; e <= d; e++) {
        auto &v = w[e][d - e];
        if (!v)
          continue;
        if (a)
          w[e + 1][d - e] += a * v;
        w[e][d - e + 1] += c * v;
      }
  };
  if (age >= 2)
    for (int t = 0; t < y; t++) {
      if (!t && ty)
        add(4 * h, 4 * h);
      else
        add(0, h);
    }
  if (age == 3)
    for (int t = 0; t < z; t++)
      add((!t && tz ? 4 : 1) * h, h);
  else
    for (int t = 0; t < z; t++)
      add((t < (age == 1 ? 2 : 1) ? 4 : 1) * h, (age == 1 && !t ? 4 : 1) * h);
  for (int t = r; t < L; t++)
    add(num[b], num[b]);
  Z sum;
  if (b)
    sum = P[b][i][k][min(L + 1, extreme - k + 1)];
  for (int d = 0; d <= top; d++) {
    int j = k + d, rem = min(y, n - x - j);
    int fage = (!b || j <= D) && j + x + y <= lim ? min(3, age + 1) : 1;
    int cap = fage == 1 ? x + (age == 1 ? z : y) : z;
    if (fage < 3)
      cap = min(n - j - (fage == 2 ? x : 0), ((cap + bins - 1) / bins) * bins);
    Z degree;
    for (int e = 0; e <= d; e++) {
      if (!w[e][d - e])
        continue;
      terms++;
      long long ptr = (((long long)key(i, k, fage > 1 ? x : 0,
                                       fage > 2 ? rem : 0, fage < 3 ? cap : 0,
                                       fage > 2   ? tag % 9
                                       : fage > 1 ? tag % 3
                                                  : 0)) *
                           4 +
                       fage) *
                          1024 +
                      d * 32 + e;
      auto res = cr[b].try_emplace(ptr);
      Z &v = res.first->second;
      if (res.second) {
        ndots++;
        for (auto &t : K[m][i][k][e][d - e]) {
          int next = 2 * t.t + (fage >= 2 ? 3 * (tag % 3) : 0) +
                     (fage >= 3 && rem ? 9 * ty : 0);
          addmul(v, t.v,
                 roll(b + 1, t.o, t.s, j - t.s, fage >= 2 ? x : 0,
                      fage >= 3 ? rem : cap, next, fage));
        }
      }
      addmul(degree, w[e][d - e], v);
    }
    addmul(sum, degree, factor[b][k][d]);
  }
  Z amount = up(invoice + rounded(sum, b));
  peak = max(peak, int(mpz_sizeinbase(amount.get_mpz_t(), 2)) - shift);
  return tab.emplace(code, std::move(amount)).first->second;
}
int main(int argc, char **argv) {
  assert(argc == 3);
  load(argv[1]);
  for (n = 7; n <= 28; n++) {
    shift = max(0, 38 * n + 89 - 240);
    terminal(argv[2]);
    terms = ndots = rows = nends = nsat = 0;
    for (int g = 0; g < 3; g++) {
      u = 16 << g;
      for (int b = g ? 4 : 10; b >= 0; b--)
        pool(b);
      Z v;
      for (int k = 0; k <= n; k++)
        v += B[n][k] * power(u - 1, n - k) * roll(0, 0, k, 0, 0, 0, 0, 3);
      for (int b = 0; b <= (g ? 4 : 10); ++b) {
        ofstream out("pages/" + to_string(n) + "_" + to_string(u) + "_" + to_string(b));
        for (const auto &p : map<int,Z>(F[b].begin(), F[b].end()))
          out << "F " << p.first << " " << (p.second >> shift) << "\n";
        if (b)
          for (int i = 0; i < 2; ++i)
            for (int k = 0; k <= n; ++k)
              out << "P " << (i*32+k) << " " << (P[b][i][k][0] >> shift) << "\n";
        assert(out.good());
      }
      cout << n << " " << u << " " << v << endl;
      cerr << n << " " << u << " " << ndots << " " << rows << " " << terms
           << " " << nsat << " " << nends << " " << peak << endl;
    }
  }
}
