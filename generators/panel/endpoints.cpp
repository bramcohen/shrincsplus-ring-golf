// Propose packed S9 endpoints. Lean checks the resulting integer fields.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using R = double;
using Bill = array<R, 67>; // mean, lanes 1..65, fallback contribution
struct Row {
  int a, b, i;
  R all, flat, v[12];
};
vector<Row> rows[48][9][9][9];
R C[29][29], guard[4][4][2];
void init() {
  for (int i = 0; i <= 28; i++) {
    C[i][0] = 1;
    for (int j = 1; j <= i; j++)
      C[i][j] = C[i - 1][j - 1] + C[i - 1][j];
  }
  ifstream f("pack_join_moments.csv");
  string s;
  getline(f, s);
  int cnt = 0;
  while (getline(f, s)) {
    replace(s.begin(), s.end(), ',', ' ');
    istringstream is(s);
    int k, r;
    R a, b, c, d;
    is >> k >> r >> a >> b >> c >> d;
    if (k < 4 && r < 4) {
      guard[k][r][0] = a / b;
      guard[k][r][1] = a / b - c / d;
      cnt++;
    }
  }
  assert(cnt == 16);
  int h, k, t, l, a, b;
  while (cin >> h >> k >> t >> l >> a >> b) {
    Row x{};
    x.a = a;
    x.b = b;
    x.i = k + t + l - a - b;
    int N = h < 32 ? 255 : h < 40 ? 1445 : 2025;
    R den = N * pow(16. * N, k) * pow(32768. * N, t + l);
    cin >> x.all >> x.flat;
    x.all /= den;
    x.flat /= 2048 * den;
    R check = x.flat;
    for (auto &v : x.v) {
      cin >> v;
      v /= 2048 * den;
      check += v;
    }
    assert(cin && abs(check / x.all - 1) < 1e-12);
    rows[h][k][t][l].push_back(x);
  }
  assert(!rows[40][2][0][0].empty());
}
long long states = 0, terms = 0, fills = 0, edges = 0, hot = 0;
int S = 0, A = 0, T = 0;
R tol = 0, grow = 0;
int prec = 0, lanes = 0, guardW = 0, shapeBits = 0;
long long protos = 0, flats = 0, addresses = 0, largest = 0, skips = 0;
struct DP {
  R rad[11][29][29]{};

  int q, u, profile, cap;
  R recent, ordinary, guardRate;
  bool normalized;
  unordered_map<int, Bill> memo, contract;
  R tail[12][29]{};
  int shape(int j) {
    return j == 0 ? 0 : j == 1 ? __builtin_ctz(u) - 3 : j < 8 ? 4 : 5;
  }
  R start(int j) {
    return j == 0   ? 0
           : j <= 2 ? u / (u - 1.)
           : j == 3 ? (2 * u - 1.) / (2 * u - 2.)
           : j == 4 ? (32 * u - 31.) / (32 * u - 32.)
                    : 1;
  }
  Bill terminal(int k, int n, int h, int w = 0) {
    R v[2] = {};
    for (int m = 0; m < 2; m++) {
      R g[5] = {1, 1, 1, 1, 1};
      if (k < 4)
        for (int i = 0; i < 4; i++)
          g[i] = guard[k][i][m];
      for (int j = 0; j < n; j++) {
        R p = (j < h ? guardRate : j < h + w ? guardW : 6) / 2048.;
        for (int i = 0; i < 4; i++)
          g[i] += p * (g[i + 1] - g[i]);
      }
      v[m] = g[0];
    }
    Bill out{};
    out[0] = v[0];
    R zm = 262144. * 4992 * 2160 -
           (36 * 614407 + 512 * 36 * 82 + 512 * 4992 * 6 * 2);
    R t = v[1] * 39 * 135 * pow(255., 15) * 16773 * 4002 * 745 * q * 16 * 25 /
          ldexp(29 * zm * 16 * 78 * max(k, 1), 80);
    for (int j = 1; j <= 65; j++) {
      t /= 2;
      out[j] = !k ? v[0] : 2 * t <= v[0] ? t : v[0] - v[0] * v[0] / (4 * t);
    }
    return out;
  }
  // A scalar upper envelope for the mean after an overflow.
  // V(j,k,x,y,h) <= tail[j][k] * lambda^(x+y+h).
  // Old x,y advance one age. Only new departures need a new factor.
  R lambda = 1.08;
  R extra[11][29][29]{};

  inline static ofstream tags{"tags.bin", ios::binary};
  inline static ofstream prot{"prot.bin", ios::binary};
  static uint64_t code(R x) {
    if (!x)
      return 0;
    int e;
    frexp(x, &e);
    int z = max(0, e - prec + 224);
    R a = ldexp(x, 224 - z);
    assert(z <= 255 && a < (1 << prec) && int(a) == a);
    return (uint64_t(z) << prec) + int(a);
  }
  static R read(uint64_t x) {
    return ldexp(x % 4096, int((x >> 12) % 256) - 224);
  }
  inline static vector<Bill> book[11][9];
  R up(R x) {
    if (x <= 0)
      return 0;
    int ex;
    R mant = frexp(x, &ex);
    int shift = max(ex - prec + 224, 0);
    R value = ldexp(ceil(ldexp(x, 224 - shift)), shift - 224);
    int e;
    R m = frexp(value, &e);
    int z = max(0, e - prec + 224);
    assert(z <= 255 && ldexp(value, 224 - z) < (1 << prec) && value >= x);
    return value;
  }
  void prepare() {
    lambda = atof(getenv("LAM"));
    R high = profile ? (profile <= 3 ? 2 : profile == 7 ? 2 : 4) : recent;
    for (int k = 0; k <= q; k++)
      for (int h = 0; h <= q - k; h++)
        tail[11][k] =
            max(tail[11][k], terminal(k, q - k, h)[0] /
                                 pow(profile >= 9 ? sqrt(lambda) : lambda, h));
    for (int j = 10; j >= 0; j--)
      for (int k = 0; k <= q; k++) {
        int s = shape(j), len = min(4, s);
        R survive = (16 - (1 << (4 - len))) / 32768.;
        R regular = start(j) * (j >= 2 ? ordinary : 1.);
        R z[29] = {};
        for (int m = 0; m <= q - k && (len || !m); m++) {
          if (k + m <= cap) {
            for (auto &x : rows[s * 8][k][m][0])
              z[m] += x.all * tail[j + 1][x.i] * pow(lambda, k + m - x.i);
          } else {
            R p[29] = {1};
            for (int b = 0; b < k + m; b++) {
              R t = b < k ? 1. / 16 : survive,
                r = (b < k ? 1. : 24. * len / 32768) - t;
              for (int i = b + 1; i >= 0; i--)
                p[i] = p[i] * r + (i ? p[i - 1] * t : 0.);
            }
            for (int i = 0; i <= k + m; i++)
              z[m] += p[i] * tail[j + 1][i] * pow(lambda, k + m - i);
          }
        }
        for (int m = 0; m <= q - k; m++)
          rad[j][k][m] = z[m];
        for (int h = 0; h <= q - k; h++) {
          R p[29] = {1}, value = 0, over = 0;
          for (int i = 0; i < q - k; i++)
            for (int b = i + 1; b > 0; b--)
              p[b] += p[b - 1] * (i < h ? high : regular);
          for (int m = 0; m <= q - k; m++) {
            value += p[m] * z[m];
            if (k + m > cap)
              over += p[m] * z[m];
          }
          extra[j][k][h] = over;
          tail[j][k] = max(
              tail[j][k], value / pow(profile >= 9 ? sqrt(lambda) : lambda, h));
        }
      }
  }
  const Bill &step(int j, int k, int x, int y, int h, int w = 0) {
    if (profile == 0 && recent == 1 && guardRate == 6)
      h = 0;
    int n = q - k - x - y - h;
    assert(0 <= w && n >= w);
    auto [it, add] = memo.try_emplace(
        ((((j * 32 + k) * 32 + x) * 32 + y) * 32 + h) * 32 + w);
    auto &v = it->second;
    if (!add)
      return v;
    if (j == 11) {
      v = terminal(k, n + h, h, w);
      for (int d = lanes + 1; d <= 65; d++)
        v[d] = v[lanes];
      return v;
    }
    if (k + x + y + h + w > S || k > A) {
      v.fill(tail[j][k] * pow(lambda, x + y + h) * pow(sqrt(lambda), w));
      return v;
    }
    int B = min(S - k - x - y - h, n);
    if (j >= 3 && w && w < B) {
      auto &u0 = step(j, k, x, y, h, 0);
      auto &u1 = step(j, k, x, y, h, B);
      for (int b = 0; b <= 66; b++)
        v[b] = (u0[b] * (B - w) + u1[b] * w) / B;
      return v;
    }
    states++;
    int s = shape(j), len = min(4, s);
    R r = start(j) * (j >= 2 ? ordinary : 1.);
    int units[] = {4, 5, 4, 3, 2, 4, 4, 7};
    R dark = normalized ? 1 - 24. * len * r / 32768 : 1;
    assert(profile < 8 || !normalized);
    R silent = normalized ? 1 - 24. * units[profile] * recent / 32768 : 1;
    R flat = extra[j][k][h + w] * pow(lambda, x + y);
    if (profile >= 9)
      flat *= pow(sqrt(lambda), h);
    v[66] = flat;
    for (int t = 0; t <= min(n, cap - k) && (len || !t); t++)
      for (int l = 0; l <= min(h, cap - k - t); l++) {
        R p = C[n][t] * C[h][l] * pow(r, t) * pow(recent, l) *
              pow(dark, n - t) * pow(silent, h - l);
        if ((profile == 10 || profile == 12) && l >= 2)
          continue;
        bool second = profile >= 11 && t == 1 && !l && j >= 3;
        R nonzeroSlot = w ? R(w) / n : 0;
        if (w && !second) {
          R mult = 0;
          for (int a = 0; a <= min(t, w); a++)
            mult += C[w][a] * C[n - w][t - a] * pow(2. / r, a);
          p *= mult / C[n][t];
        }
        bool spike = profile >= 8 && l == 1;
        if (profile >= 8 && l > 1)
          p *= pow(4., l);
        // If all continuations for the current active subset are assigned the
        // scalar tail, do not enumerate duration bins or different arrival
        // roles. Charge the largest raw multiplier to every recent occurrence,
        // retaining the selection polynomial.
        if (k + t + l > A || k + t + x + y + h > S || t + l > T) {
          R big = rad[j][k][t + l] * p * pow(lambda, x + y) *
                  pow(sqrt(lambda), h - l) * (spike ? 4 : 1) *
                  (second ? 1 + nonzeroSlot : 1);
          flat += big;
          v[66] += big;
          continue;
        }
        terms++;
        int z = l ? (profile >= 8 ? int(spike) : profile) : 0;
        int key =
            (((((j * 32 + k) * 32 + x) * 32 + y) * 9 + t + (z ? 0 : l)) * 9 +
             (z ? l : 0));
        int actual = h - l, M = min(S, q) - k - x - y - t - l;
        assert(0 <= actual && actual <= M);
        auto contractAt = [&](int nextW) -> pair<Bill *, Bill *> {
          int id = key * 32 + nextW;
          auto [ptr, fresh] = contract.try_emplace(id);
          auto &g = ptr->second;
          if (fresh) {
            // A synthetic slot profile changes the local weight, never the
            // physical output.

            auto fill = [&](int role, Bill &g, int t, int l) {
              fills++;
              for (auto &e :
                   rows[s * 8 + role][k][t + (role ? 0 : l)][role ? l : 0]) {
                edges++;
                auto &dst = step(j + 1, e.i, y + e.b, e.a, x, nextW);
                g[66] += e.all * dst[66];
                R base = e.flat * dst[0];
                for (int i = 0; i <= 65; i++)
                  g[i] += base;
                for (int d = 0; d < 12; d++)
                  if (e.v[d]) {
                    hot += (!d);
                    R w = e.v[d];
                    g[0] += w * dst[0];
                    int shift = d - t - l;
                    int b = 1;
                    for (; b < -shift; b++)
                      g[b] += w * dst[0];
                    for (; b <= min(65, 65 - shift); b++)
                      g[b] += w * dst[b + shift];
                    for (; b <= 65; b++)
                      g[b] += w * dst[65];
                  }
              }
            };
            if (!spike) {
              fill(z, g, t, l);
              if (second) {
                auto &boost = contract[id + 1200000000];
                fill(1, boost, 0, 1);
              }
            } else {
              Bill p1{}, p2{}, p5{}, p6{};
              fill(1, p1, t, l);
              fill(2, p2, t, l);
              fill(5, p5, t, l);
              fill(6, p6, t, l);
              for (int b = 0; b <= 66; b++) {
                R c = p5[b] / 4, d = p6[b] / 4, beta = (p2[b] - c - d) / 2,
                  a = (p1[b] - beta - c - d) / 2;
                R scale = p1[b] + p2[b] + p5[b] + p6[b];
                assert(min({a, beta, c, d}) >= -1e-10 * scale);
                g[b] = max({4 * a + 2 * beta + c + d, 4 * beta + 2 * c + d,
                            4 * c + 2 * d, 4 * d});
              }
            }
          }
          return {&g, second ? &contract.at(id + 1200000000) : nullptr};
        };
        bool blend = j >= 2 && j < 10 && actual && actual < M;
        auto [u0, d0] = contractAt(blend ? 0 : actual);
        auto [u1, d1] = blend ? contractAt(M) : make_pair(u0, d0);
        auto line = [&](Bill *a, Bill *c) {
          Bill out = *a;
          if (blend)
            for (int b = 0; b <= 66; b++)
              out[b] = ((*a)[b] * (M - actual) + (*c)[b] * actual) / M;
          return out;
        };
        auto g = line(u0, u1);
        if (second && w) {
          auto boost = line(d0, d1);
          for (int i = 0; i <= 66; i++)
            v[i] += p * (g[i] + nonzeroSlot * (boost[i] - g[i]));
        } else
          for (int i = 0; i <= 66; i++)
            v[i] += p * g[i];
      }
    for (int b = 0; b <= 65; b++)
      v[b] += flat;
    for (int i = lanes + 1; i <= 65; i++)
      v[lanes] = max(v[lanes], v[i]);
    for (int i = lanes + 1; i <= 65; i++)
      v[i] = v[lanes];
    if (!tol) {
      skips++;
      return v;
    }

    Bill raw = v;
    for (int i = 0; i < 66; i++)
      v[i] += ldexp(v[i], -30);
    auto &bank = book[j][k];
    auto emit = [&](R a, R b = 0, int slot = 0) {
      assert(prec == 12 && shapeBits == 20 && lanes == 48 && slot < 4096);
      uint64_t tag = code(a) + (code(b) << 20) + (uint64_t(slot) << 40);
      uint64_t id = q;
      for (auto field : {u / 16, j, k, x, y, h, w})
        id = id * 32 + field;
      tags.write((char *)&id, 8);
      tags.write((char *)&tag, 8);
      assert(read(tag) == a && read(tag >> 20) == b);
      for (int i = 0; i < 66; i++) {
        auto z = b ? bank.at(slot)[min(i, 48)] : 0.;
        assert(read(tag) + read(tag >> 20) * z == v[i] &&
               v[i] >= raw[i] * (1 + ldexp(1., -31)));
      }
    };
    R minV = *min_element(v.begin(), v.begin() + 66),
      maxV = *max_element(v.begin(), v.begin() + 66);
    R slack =
        j ? min(0.75, tol * pow(grow, max(0, k + x + y + h - 3))) : 0.0002;
    if (maxV <= minV * (1 + slack)) {
      flats++;
      for (int i = 0; i < 66; i++)
        v[i] = up(maxV);
      emit(v[0]);
      return v;
    }
    auto &shapes = book[j][k];
    R curr = up(minV);
    int index = 0;
    for (auto &z : shapes) {
      R low = 0, high = maxV * (1 + slack);
      for (int i = 0; i <= lanes && low <= high; i++) {
        if (!z[i]) {
          if (v[i] > curr)
            high = -1;
          continue;
        }
        low = max(low, (v[i] - curr) / z[i]);
        high = min(high, (v[i] * (1 + slack) - curr) / z[i]);
      }
      low = up(low);
      if (low <= high) {
        addresses += 1 + int(log2(index + 1));
        for (int i = 0; i < 66; i++) {
          R u = curr + low * z[i];
          assert(u >= v[i] * (1 - 1e-14));
          v[i] = u;
        }
        emit(curr, low, index);
        return v;
      }
      index++;
    }
    addresses += 1 + int(log2(index + 1));
    largest = max(largest, (long long)index + 1);
    Bill z{};
    R scale = up(maxV - minV);
    for (int i = 0; i < 66; i++) {
      z[i] = ldexp(ceil(ldexp((v[i] - minV) / (maxV - minV), shapeBits)),
                   -shapeBits);
      R u = curr + scale * z[i];
      assert(u >= v[i] * (1 - 1e-14));
      v[i] = u;
    }
    shapes.push_back(z);
    protos++;
    emit(curr, scale, index);
    uint32_t id = (j * 16 + k) * 4096 + index;
    prot.write((char *)&id, 4);
    for (int i = 0; i <= 48; i++) {
      uint32_t a = ldexp(z[i], shapeBits);
      assert(a <= (1 << 20) && ldexp(a, -20) == z[i]);
      prot.write((char *)&a, 4);
    }

    return v;
  }
  void run() {
    if (profile >= 9)
      lambda = 1.1664;
    if (u != 16) {
      for (auto it = memo.begin(); it != memo.end();)
        if ((it->first >> 25) < 5)
          it = memo.erase(it);
        else
          ++it;
      for (auto it = contract.begin(); it != contract.end();)
        if ((it->first % 1200000000) / (32768 * 81 * (profile >= 9 ? 32 : 1)) <
            5)
          it = contract.erase(it);
        else
          ++it;
      for (auto &row : tail)
        for (auto &v : row)
          v = 0;
    }
    prepare();
    R a = 0, b = 0, c = 0;
    for (int k = 1; k <= q; k++) {
      R p = C[q][k] * pow(u - 1., q - k) / pow(u, q);
      auto &v = step(0, k, 0, 0, 0);
      a += p * v[0];
      b += p * v[16];
      c += p * v[66];
    }
    cout << q << ',' << u << ',' << profile << ',' << recent << ',' << ordinary
         << ',' << guardRate << ',' << normalized << ',' << cap << ','
         << setprecision(16) << a << ',' << b << ',' << c << '\n';
  }
};
int main(int argc, char **argv) {
  init();
  assert(argc == 11);
  tol = atof(getenv("TOL"));
  grow = atof(getenv("RATIO"));
  prec = atoi(getenv("PREC"));
  lanes = atoi(getenv("LANES"));
  guardW = atoi(getenv("GUARDW"));
  shapeBits = atoi(getenv("SHAPE"));
  S = atoi(argv[8]);
  A = atoi(argv[9]);
  T = atoi(argv[10]);
  for (int q = 1; q <= atoi(argv[1]); q++) {
    DP d{};
    for (int u : {16, 32, 64}) {
      d.q = q;
      d.u = u;
      d.profile = atoi(argv[2]);
      d.recent = atof(argv[3]);
      d.ordinary = atof(argv[4]);
      d.guardRate = atof(argv[5]);
      d.normalized = atoi(argv[6]);
      d.cap = atoi(argv[7]);
      d.run();
    }
  }
  cerr << protos << "," << flats << "," << addresses << "," << largest << ","
       << skips << "," << states << "," << terms << "," << fills << "," << edges
       << "," << hot << "\n";
}