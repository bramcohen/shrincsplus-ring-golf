// Product ALL. Optionally compare the packed transfer with each scalar lane.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Run with checks enabled"
#endif
namespace {
using Z = mpz_class;
using Q = mpq_class;
using Key = std::uint64_t;
using namespace std;
constexpr int stride = 192;
// L is the last positive lane. The binary scales are 2^R for rank rows,
// 2^B for selection and 2^(prec + inc*(11-j)) for a block-j value.
constexpr int L = 48, R = 60, B = 20, prec = 40, inc = 12;
constexpr int A = 8, S = 9, T = 4;
bool shadow = false;
constexpr int olderCut = 0;
const Q quiet(39, 40);
Z unit = Z(1) << stride, mask = unit - 1, span, ones, lo, hi, roundup;
unsigned C[29][29];
Q g[32], refund[29];
long long visited[12]{}, charged[12]{}, folds[12]{}, added[12]{};
int largest[12]{}, outer[12]{};
template <class... Ts> Key key(Ts... parts) {
  static_assert(sizeof...(parts) <= 12);
  assert(((0 <= parts && parts < 32) && ...));
  Key x = 0;
  ((x = x * 32 + parts), ...);
  return x;
}
int bits(const Z &z) { return mpz_sizeinbase(z.get_mpz_t(), 2); }
int power(int j) { return prec + (11 - j) * inc; }
Z powz(unsigned n, int d) {
  Z z;
  assert(d >= 0);
  mpz_ui_pow_ui(z.get_mpz_t(), n, d);
  return z;
}
Q ratio(const Z &x, const Z &y) {
  assert(y > 0);
  Q a(x, y);
  a.canonicalize();
  return a;
}
Z up(const Z &a, const Z &b) {
  assert(a >= 0 && b > 0);
  Z z;
  mpz_cdiv_q(z.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return z;
}
Z up(const Q &q, int p) { return up(q.get_num() << p, q.get_den()); }
void start() {
  span = (Z(1) << (stride * (L + 1))) - 1;
  ones = span / mask;
  lo = ((Z(1) << (stride * 4)) - 1) / mask;
  hi = (((Z(1) << (stride * 15)) - 1) / mask) << (stride * (L + 5));
  roundup = ((Z(1) << (R + B - inc)) - 1) * ones;
  for (int n = 0; n <= 28; n++) {
    C[n][0] = 1;
    for (int k = 1; k <= n; k++)
      C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
  }
  g[0] = 1;
  for (int i = 1; i < 32; i++)
    g[i] = g[i - 1] * Q(111, 100);
  refund[0] = 1;
  for (int i = 1; i < 29; i++)
    refund[i] = refund[i - 1] / quiet;
}
struct Edge {
  int a, b, i;
  Z flat, all, poly;
  vector<pair<int, Z>> coefficients;
};
vector<Edge> rows[6][3][9][5];
void load(const char *file) {
  ifstream in(file);
  int j, r, k, m, a, b, cnt = 0;
  while (in >> j >> r >> k >> m >> a >> b) {
    Edge e{a, b, k + m - a - b, {}, {}, {}, {}};
    in >> e.flat;
    e.all = e.flat;
    assert(j >= 0 && j < 6 && r >= 0 && r < 3 && k >= 0 && k <= A && m >= 0 &&
           m <= T && k + m <= A && a >= 0 && b >= 0 && e.i >= 0 && e.flat >= 0);
    for (int d = -4; d <= 15; d++) {
      Z w;
      in >> w;
      assert(w >= 0);
      if (shadow && w)
        e.coefficients.emplace_back(d, w);
      e.poly += w << (stride * (15 - d));
      e.all += w;
    }
    assert(in && e.all > 0 && e.all < unit);
    rows[j][r][k][m].push_back(std::move(e));
    cnt++;
  }
  assert(in.eof() && cnt == 5863);
  cerr << "rows " << cnt << "\n";
}
struct Data {
  int q = 0, u = 0;
  Q rate[11], root[29], rad[11][9][29];
  Z guard[9][5][66];
  void read(const char *file) {
    ifstream f(file);
    int p;
    f >> q >> u >> p;
    assert(f && q >= 1 && q <= 28 && (u == 16 || u == 32 || u == 64) &&
           p == 244);
    Z den = Z(1) << p;
    auto next = [&]() {
      Z x;
      f >> x;
      assert(f && x >= 0);
      return ratio(x, den);
    };
    for (int k = 0; k <= q; k++)
      root[k] = next();
    for (int j = 0; j < 11; j++) {
      int a, b;
      f >> a >> b;
      assert(f && a >= 0 && b > 0);
      rate[j] = ratio(a, b);
      for (int k = 0; k <= min(q, A); k++)
        for (int m = 0; m <= q - k; m++)
          rad[j][k][m] = next();
    }
    for (int k = 0; k <= min(q, A); k++)
      for (int r = 0; r <= 4; r++)
        for (int i = 0; i < 66; i++) {
          Z &v = guard[k][r][i];
          f >> v;
          assert(f && v >= 0 && (!i || v <= guard[k][r][i - 1]));
        }
    f >> ws;
    assert(f.eof());
  }
  int shape(int j) const {
    return j == 0   ? 0
           : j == 1 ? (u == 16   ? 1
                       : u == 32 ? 2
                                 : 3)
           : j < 8  ? 4
                    : 5;
  }
};
// top is the mean in lane zero. Pad duplicates the two endpoints so
// that one integer product implements all shifts from -4 through 15.
struct Column {
  Z top, panel;
  void check(int j) {
    assert(top >= 0 && top < unit && (panel & mask) == top);
    largest[j] = max(largest[j], bits(top));
  }
  Z pad() const {
    return (panel << (stride * 4)) + lo * top + hi * (panel >> (stride * L));
  }
};
// The optional cross-check uses ordinary scalar products and division.
using Plain = array<Z, L + 1>;
Plain decode(Z z) {
  Plain v;
  for (int i = 0; i <= L; i++) {
    v[i] = z & mask;
    z >>= stride;
  }
  assert(z == 0);
  return v;
}
void check(const Column &c, const Plain &v, int shift) {
  auto actual = decode(c.panel);
  for (int i = 0; i <= L; i++) {
    assert(actual[i] == up(v[i], Z(1) << shift));
    if (i)
      assert(actual[i - 1] >= actual[i]);
  }
}
void sumRow(Plain &v, const Edge &e, const Column &child) {
  const auto u = decode(child.panel);
  v[0] += e.all * u[0];
  Z flat = e.flat * u[0];
  for (int i = 1; i <= L; i++)
    v[i] += flat;
  for (auto &[d, m] : e.coefficients)
    for (int i = 1; i <= L; i++)
      v[i] += m * u[clamp(i + d, 0, L)];
}
void mix(Plain &v, const Column &c, const Z &amount, int d) {
  const auto u = decode(c.panel);
  for (int i = 0; i <= L; i++)
    v[i] += amount * u[i ? min(i + d, L) : 0];
}
Column guard(const Data &d, int k, int n, int h, int w) {
  array<Z, 5> law{1};
  Z denom = 1;
  for (int i = 0; i < n + h; i++) {
    int p = (i < h ? 48 : i < h + w ? 12 : 6) * quiet.get_den().get_ui();
    int b = 2048 * quiet.get_num().get_ui();
    assert(0 <= p && p <= b);
    for (int t = 4; t > 0; --t)
      law[t] = p * law[t - 1] + (t == 4 ? b : b - p) * law[t];
    law[0] *= b - p;
    denom *= b;
  }
  assert(law[0] + law[1] + law[2] + law[3] + law[4] == denom);
  Column out;
  for (int i = L; i >= 0; i--) {
    Z z = 0;
    for (int t = 0; t <= 4; t++)
      z += law[t] * d.guard[k][t][i];
    out.top = up(z, denom << (244 - prec));
    assert(out.top < unit);
    out.panel <<= stride;
    out.panel += out.top;
  }
  out.check(11);
  return out;
}
// The quota has four possible shifts. Charge the third and all further
// marked pairs at floor(n/2), keeping the uncapped factorial moments.
using Law = array<Q, 4>;
Law quota(int n, int u, int seen) {
  if (n < 2)
    return {1, 0, 0, 0};
  const int cap = n / 2, base = min(cap, max(1, seen / 2));
  Q rho = 1 / (16 * (u - 1) * quiet);
  Q v = 1;
  Law law{};
  Q last = 1;
  for (int a = 0; a <= 3; a++) {
    int m = n - 2 - 2 * a;
    if (m < 2 || a == 3)
      v = 0;
    else
      v *= C[m][2] * rho / (a + 1);
    Q next = min(Q(1), v), pay = last - next;
    assert(pay >= 0);
    last = next;
    int t = a == 3 ? cap : min(cap, base + a);
    Q x = ratio(16 * n, n + 30 * t);
    assert(1 <= x && x <= 8);
    if (x <= 2) {
      law[0] += pay * (2 - x);
      law[1] += pay * (x - 1);
    } else if (x <= 4) {
      law[1] += pay * (4 - x) / 2;
      law[2] += pay * (x - 2) / 2;
    } else {
      law[2] += pay * (8 - x) / 4;
      law[3] += pay * (x - 4) / 4;
    }
  }
  assert(law[0] + law[1] + law[2] + law[3] == 1);
  return law;
}
struct Eval {
  const Data &base;
  const Data *current;
  int q;
  unordered_map<Key, Column> states, contracts;
  unordered_map<Key, Q> spills;
  unordered_map<Key, vector<Q>> weights;
  map<int, Law> mixtures;
  explicit Eval(const Data &src) : base(src), current(&src), q(src.q) {}
  int tag(int j) { return j < 5 ? current->u / 16 : 0; }
  const vector<Q> &select(int j, int n, int w) {
    auto [it, add] = weights.try_emplace(key(j, tag(j), n, w));
    auto &z = it->second;
    if (add) {
      z.resize(n + 1);
      z[0] = 1;
      Q rate = current->rate[j];
      for (int i = 0; i < n; i++)
        for (int t = i + 1; t > 0; --t)
          z[t] += z[t - 1] * (i < w ? Q(2) : rate);
    }
    return z;
  }
  // The first failed test sees at most n labels still needing a quiet
  // refund. Here n counts free and older labels, and q is the full load.
  Q drop(int j, int k, int n, int w, int h, int blocked) {
    Q total = 0;
    for (int l = 0; l <= h; l++) {
      auto [it, fresh] = spills.try_emplace(key(j, tag(j), k, n, w, l));
      if (fresh) {
        const auto &r = select(j, n, w);
        for (int t = 0; t <= n; t++)
          if (k + t + l > A || t + l > T || q - n + t > S)
            it->second += r[t] * current->rad[j][k][t + l];
      }
      total += it->second * C[h][l] * (1 << (2 * l)) * g[h - l];
    }
    return total * refund[n] * g[2 * blocked];
  }
  const Column &rank(int j, int k, int x, int y, int m, int older, int role) {
    auto [it, add] =
        contracts.try_emplace(key(j, tag(j), k, x, y, m, older, role));
    Column &out = it->second;
    if (!add)
      return out;
    folds[j]++;
    Plain audit;
    Z raw = 0, flat = 0;
    for (auto &e : rows[current->shape(j)][role][k][m]) {
      const auto &v = step(j + 1, e.i, y + e.b, e.a, x, older);
      out.top += e.all * v.top;
      flat += e.flat * v.top;
      if (e.poly != 0)
        raw += e.poly * v.pad();
      if (shadow)
        sumRow(audit, e, v);
      charged[j]++;
    }
    // Every raw coefficient is at most the unshifted all-mass dot
    // product. The check holds before extracting any digits.
    outer[j] = max(outer[j], bits(out.top));
    assert(out.top < unit);
    out.panel = ((raw >> (stride * 19)) & span) + flat * ones;
    out.panel += out.top - (out.panel & mask);
    assert((out.panel & mask) == out.top && out.panel <= span);
    if (shadow)
      check(out, audit, 0);
    return out;
  }
  const Column &step(int j, int k, int x, int y, int h, int w) {
    int n = q - k - x - y - h;
    assert(0 <= w && w <= n && q - n + w <= S && k <= A);
    auto [it, add] = states.try_emplace(key(j, tag(j), k, x, y, h, w));
    Column &out = it->second;
    if (!add)
      return out;
    visited[j]++;
    if (j == 11) {
      out = guard(base, k, n, h, w);
      return out;
    }
    assert(j < 4 || w <= olderCut || w == min(q, S) - k - x - y - h);
    // Pay the price outside the detailed budget with the scalar radius.
    int scale = power(j + 1) + R + B;
    Z acc = up(drop(j, k, n, w, h, x + y), scale);
    Z packed = acc * ones;
    Plain audit;
    if (shadow)
      audit.fill(acc);
    const auto &z = select(j, n, w);
    const Law fixed{1, 0, 0, 0};
    for (int t = 0; t <= min({n, j ? T : 0, S - q + n}); t++) {
      for (int l = 0; l <= min({h, T - t, A - k - t}); l++) {
        int m = t + l, remain = h - l, M = min(q, S) - k - x - y - m;
        assert(0 <= remain && remain <= M);
        int seen = min(q, k + x + y + h + w + t);
        if (j == 3 && !mixtures.count(seen))
          mixtures[seen] = quota(q, current->u, seen);
        const Law &law = j == 3 ? mixtures.at(seen) : fixed;
        auto pay = [&](int role, int older, const Q &mult) {
          if (!mult)
            return;
          auto &col = rank(j, k, x, y, m, older, role);
          if (!col.top)
            return;
          for (int d = 0; d <= 3; d++)
            if (law[d]) {
              Z c = up(mult * law[d], B);
              acc += c * col.top;
              if (!d)
                packed += c * col.panel;
              else {
                Z top = col.panel >> (stride * L);
                Z shifted = col.panel >> (stride * d);
                shifted += col.top - (shifted & mask);
                for (int i = 0; i < d; i++)
                  shifted += top << (stride * (L - i));
                packed += c * shifted;
              }
              if (shadow)
                mix(audit, col, c, d);
              added[j]++;
            }
        };
        // In the next blocks 4..10 interpolate the older count
        // above olderCut. M is independent of the exit row.
        auto offer = [&](int role, const Q &mult) {
          if (3 <= j && j < 10 && olderCut < remain && remain < M) {
            pay(role, olderCut, mult * ratio(M - remain, M - olderCut));
            pay(role, M, mult * ratio(remain - olderCut, M - olderCut));
          } else
            pay(role, remain, mult);
        };
        if (t == 1 && l == 0) {
          offer(0, (n - w) * current->rate[j] / quiet);
          if (w)
            offer(1, w * current->rate[j] * refund[1]);
        } else {
          Q p = z[t] * C[h][l];
          p *= refund[m];
          if (l >= 2)
            p *= 1 << (2 * l);
          offer(l == 1 ? 2 : 0, p);
        }
      }
    }
    // One upward rounding after the two products. Masking clears
    // any low bits shifted down from the adjacent lane.
    int shift = R + B - inc;
    outer[j] = max(outer[j], bits(acc));
    assert(acc + (Z(1) << shift) <= unit);
    out.top = (acc + (Z(1) << shift) - 1) >> shift;
    out.panel = ((packed + roundup) >> shift) & ((unit >> shift) - 1) * ones;
    out.check(j);
    if (shadow)
      check(out, audit, shift);
    return out;
  }
  void run(const Data &data) {
    current = &data;
    mixtures.clear();
    int u = current->u;
    assert(q == data.q && base.u == 16);
    for (int j = 5; j < 11; j++) {
      assert(data.rate[j] == base.rate[j]);
      for (int k = 0; k <= min(A, q); k++)
        for (int m = 0; m <= q - k; m++)
          assert(data.rad[j][k][m] == base.rad[j][k][m]);
    }
    Q M = 0, E = 0;
    // Relative thresholds at the root are 1, 149/82, 745/207.
    int t = u == 64 ? 17 : 16;
    Q r = u == 16 ? Q(0) : u == 32 ? Q(67, 82) : Q(331, 414);
    for (int k = 1; k <= q; k++) {
      Q p = ratio(powz(u - 1, q - k) * C[q][k], powz(u, q));
      if (k > A) {
        M += p * data.root[k];
        E += p * data.root[k];
        continue;
      }
      auto &v = step(0, k, 0, 0, 0, 0);
      p /= refund[q - k] * powz(2, power(0));
      M += p * v.top;
      E += p * ((1 - r) * ((v.panel >> (stride * t)) & mask) +
                r * ((v.panel >> (stride * (t + 1))) & mask));
    }
    assert(0 <= E && E <= M && M <= 1);
    cout << q << ' ' << u << ' ' << E << ' ' << M << endl;
  }
};
} // namespace
int main(int argc, char **argv) {
  shadow = argc > 1 && string(argv[1]) == "--check";
  int begin = shadow ? 2 : 1;
  assert(argc == begin + 85);
  start();
  load(argv[begin]);
  for (int q = 1; q <= 28; q++) {
    int file = begin + 1 + 3 * (q - 1);
    Data fixed;
    fixed.read(argv[file]);
    assert(fixed.q == q && fixed.u == 16);
    Eval ev(fixed);
    ev.run(fixed);
    for (int a = 1; a < 3; a++) {
      Data alt;
      alt.read(argv[file + a]);
      assert(alt.u == (16 << a));
      ev.run(alt);
    }
  }
  cerr << "block states exits contractions adds stateBits intermediateBits\n";
  for (int j = 0; j < 12; j++)
    cerr << j << ' ' << visited[j] << ' ' << charged[j] << ' ' << folds[j]
         << ' ' << added[j] << ' ' << largest[j] << ' ' << outer[j] << '\n';
  auto sum = [](const auto &v) {
    return accumulate(std::begin(v), std::end(v), 0LL);
  };
  assert(sum(visited) == 418082 && sum(charged) == 8250270 &&
         sum(folds) == 739328 && sum(added) == 4320908);
}
