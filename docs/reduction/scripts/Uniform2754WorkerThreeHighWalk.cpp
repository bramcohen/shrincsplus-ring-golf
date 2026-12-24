// Upper bounds for nonnegative terminal sums. Inputs come from the Python driver.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for the price replay
#endif

using namespace std;
using U64 = uint64_t;
using Wide = unsigned __int128;
using Key = U64;
constexpr int N = 29;
int q, minimumDegree;

template <class... Ts> Key key(Ts... xs) {
  static_assert(sizeof...(xs) <= 12);
  Key k = 0;
  assert(((unsigned(xs) < 32) && ...));
  ((k = (k << 5) | unsigned(xs)), ...);
  return k;
}

// Value m * 2^e. Nonzero mantissas have 64 significant bits.
// Only align and reduce discard low bits. Both round toward +infinity.
struct Bound {
  U64 m = 0;
  int e = 0;
  explicit operator bool() const { return m != 0; }
  Bound shift(int n) const { return m ? Bound{m, e + n} : Bound{}; }

  static Bound whole(U64 n) {
    if (!n)
      return {};
    int bits = countl_zero(n);
    return {n << bits, -bits};
  }

  static Bound reduce(Wide x, int d, int e) {
    Wide y = (x >> d) + ((x & ((Wide(1) << d) - 1)) != 0);
    if (y >> 64) {
      assert(y == (Wide(1) << 64));
      return {U64(1) << 63, e + d + 1};
    }
    assert(y >= Wide(1) << 63);
    return {U64(y), e + d};
  }

  static Bound integer(Wide n) {
    U64 hi = n >> 64;
    return hi ? reduce(n, 64 - countl_zero(hi), 0) : whole(U64(n));
  }

  static U64 align(U64 n, int d) {
    if (d >= 64)
      return n != 0;
    return (n >> d) + ((n & ((U64(1) << d) - 1)) != 0);
  }

  Bound ceiling() const { return e < 0 ? whole(align(m, -e)) : *this; }
  Bound &operator+=(Bound b) {
    if (!b.m)
      return *this;
    if (!m) {
      *this = b;
      return *this;
    }
    if (e < b.e)
      swap(*this, b);
    Wide y = Wide(m) + align(b.m, e - b.e);
    if (y >> 64)
      *this = reduce(y, 1, e);
    else
      m = U64(y);
    return *this;
  }
  friend Bound operator+(Bound a, Bound b) { return a += b; }
  friend Bound operator*(Bound a, Bound b) {
    if (!a.m || !b.m)
      return {};
    Wide n = Wide(a.m) * b.m;
    return reduce(n, (n >> 127) ? 64 : 63, a.e + b.e);
  }
};
using V = vector<Bound>;
const Bound one = Bound::whole(1);
Bound power(Bound x, int n) {
  assert(n >= 0);
  Bound z = one;
  for (int i = 0; i < n; ++i)
    z = z * x;
  return z;
}
Bound readBound() {
  Bound z;
  cin >> z.m >> z.e;
  assert(cin && (!z.m || z.m >> 63));
  return z;
}

using Pair = pair<int, int>;
int slot(int a, int b) {
  return (a + b) * (a + b + 1) / 2 + b;
}
int sizeOf(int n) {
  return (n + 1) * (n + 2) / 2;
}
// These products have at most 28 factors. Their coefficient sum is at most 17^28.
using Exact = vector<Wide>;

void append(Exact &v, int n, int left, int right) {
  for (int t = n - 1; t >= 0; --t)
    for (int j = 0; j <= t; ++j) {
      Wide x = v[slot(t - j, j)];
      v[slot(t - j + 1, j)] += x * left;
      v[slot(t - j, j + 1)] += x * right;
    }
}

vector<Pair> options(int t, int n) {
  vector<Pair> v;
  for (int a = 0; a <= 1; ++a)
    for (int b = 0; b <= 1; ++b) {
      if (a + b > n || (a && t != 1 && t != 2) || (b && t < 2))
        continue;
      v.emplace_back(a, b);
    }
  return v;
}

unordered_map<Key, V> coldCache;
const V &cold(int n, int y, int z, int ty, int tz) {
  auto [it, inserted] = coldCache.try_emplace(key(n, y, z, ty, tz));
  auto &out = it->second;
  if (!inserted)
    return out;
  Exact best(sizeOf(n));
  for (auto [a, b] : options(ty, y))
    for (auto [c, d] : options(tz, z)) {
      if (a + b + c + d > n)
        continue;
      int Y = min(y, n - c - d), Z = min(z, n - Y);
      assert(a + b <= Y && c + d <= Z);
      Exact h(best.size());
      h[0] = 1;
      int deg = 0;
      auto put = [&](int count, int l, int r) {
        assert(count >= 0);
        for (int j = 0; j < count; ++j)
          append(h, ++deg, l, r);
      };
      put(n - Y - Z, 1, 1);
      put(Z - c - d, 1, 2);
      put(c, 1, 4);
      put(d, 1, 8);
      put(Y - a - b, 2, 2);
      put(a, 4, 4);
      put(b, 8, 8);
      assert(deg == n);
      for (size_t j = 0; j < h.size(); ++j)
        best[j] = max(best[j], h[j]);
    }
  for (auto x : best)
    out.push_back(Bound::integer(x));
  return out;
}

struct Hot {
  int t, h, late;
  Bound w;
};
vector<Hot> hot[N][4];
// Subtract the quiet part in exact integers before converting to bounds.
void makeHot() {
  for (int n = 0; n <= q; ++n)
    for (int t = 0; t < 4; ++t) {
      Exact quiet(sizeOf(n)), loud(sizeOf(n));
      for (auto [a, b] : options(t, n)) {
        Exact x(sizeOf(n)), y(sizeOf(n));
        x[0] = y[0] = 1;
        for (int j = 1; j <= n; ++j) {
          int w = j <= b ? 8 : j <= a + b ? 4 : 2;
          append(x, j, w, w);
          append(y, j, w == 8 ? 0 : w, w);
        }
        for (size_t i = 0; i < x.size(); ++i) {
          assert(y[i] <= x[i]);
          quiet[i] = max(quiet[i], y[i]);
          loud[i] = max(loud[i], x[i] - y[i]);
        }
      }
      for (int i = 0; i <= n; ++i)
        for (int h = 0; h + i <= n; ++h) {
          int k = slot(i, h);
          if (quiet[k])
            hot[n][t].push_back({i, h, i, Bound::integer(quiet[k])});
          if (loud[k])
            hot[n][t].push_back({i, h, max(0, i - 1), Bound::integer(loud[k])});
        }
    }
}

// Menus are passed with the ticket denominators and the rank unit removed.
struct Ticket {
  int n, a, h;
  Bound w;
};
struct Rate {
  int v, j;
  Bound w;
};
struct Target {
  int k, e, l, off;
  Bound w;
};
using Tickets = vector<Ticket>;
Tickets rear[2][2][16][12];
vector<Rate> rates[N][N][N];
Bound falling[N][N], chooseN[N][N], sleepy[6][N][N][N];
using Parts = array<V, 2>;
unordered_map<Key, Parts> joined;

void initTables() {
  for (int n = 0; n <= q; ++n) {
    Wide a = 1, b = 1;
    for (int i = 0; i <= n; ++i) {
      if (i) {
        a *= n + 1 - i;
        b = b * (n + 1 - i) / i;
      }
      falling[n][i] = Bound::integer(a);
      chooseN[n][i] = Bound::integer(b);
    }
  }
  for (int j = 0; j <= min(5, q); ++j) {
    for (int y = 0; y + j <= q; ++y)
      sleepy[j][0][0][y] = readBound();
    for (int n = 1; n + j <= q; ++n)
      for (int e = 0; e <= n; ++e) {
        auto &prev = sleepy[j][n - 1][max(0, e - 1)];
        for (int y = 0; y + j + n <= q; ++y)
          sleepy[j][n][e][y] = prev[y] + prev[y + 1].shift(e ? -8 : -11);
      }
  }
  int count;
  cin >> count;
  while (count--) {
    int s, p, t, v, j;
    cin >> s >> p >> t >> v >> j;
    assert(cin && s + p <= q && t <= p && v < 16 && j <= s + p && j <= 6);
    rates[s][p][t].push_back({v, j, readBound()});
  }
  cin >> count;
  while (count--) {
    int big, rad, v, lim, n, a, h;
    cin >> big >> rad >> v >> lim >> n >> a >> h;
    assert(cin && big < 2 && rad < 2 && v < 16 && lim < 12 && n <= q && a <= n && h <= n);
    rear[big][rad][v][lim].push_back({n, a, h, readBound()});
  }
}

struct Row {
  int a, y;
  Bound w;
};
// One front row, indexed in the driver by count, rank, first date and high bits.
struct Group {
  int c, r, d;
  Tickets left[2];
  array<vector<Target>, N> masks;
  map<Pair, array<vector<Row>, N>> quotes;
  unordered_map<Key, Bound> dots, fees;
  const vector<Row> &rows(int v, int limit, int D) {
    auto [it, inserted] = quotes.try_emplace(Pair{v, limit});
    auto &table = it->second;
    if (!inserted)
      return table[D];
    Bound pool[N][N][N]{};
    int B = q - c;
    for (int big = 0; big <= (q > 12); ++big) {
      for (const auto &[n, a0, h, x] : left[big]) {
        assert(a0 == 0 && n >= minimumDegree);
        if (n > B)
          continue;
        for (const auto &[e, a, j, y] : rear[big][r != 0][v][limit]) {
          if (a > c || e - a > B || (n > 12 || e > 12) != big)
            continue;
          int lo = max(0, n + e - a - B), hi = min(h, e - a);
          if (lo > hi)
            continue;
          Bound value = x * y;
          for (int i = lo; i <= hi; ++i) {
            int k = n + e - a - i, f = h - i + j;
            assert(k <= B && f <= k + a);
            pool[k][a][f] += value * chooseN[h][i] * falling[e - a][i];
          }
        }
      }
    }
    for (int k = minimumDegree; k <= B; ++k)
      for (int a = 0; a <= c; ++a)
        for (int y = 0; y <= k + a; ++y)
          if (auto x = pool[k][a][y])
            table[k].push_back({a, y, x});
    return table[D];
  }

  // The rank, the row factorial, and the factor 2048^(-D) are applied in tariff.
  Bound dot(int s, int recent, int D, int v, int j, int limit) {
    if (v != 4 && v != 8)
      limit = 0;
    recent = j == 6 ? 0 : max(0, recent - j);
    auto [it, inserted] = dots.try_emplace(key(s, recent, D, v, j, limit));
    if (!inserted)
      return it->second;
    Bound sum;
    for (const auto &[a, y, x] : rows(v, limit, D)) {
      if (a > c - s)
        continue;
      Bound t;
      if (j == 6) {
        if (y)
          continue;
        t = one;
      } else {
        int length = q - j - D - a, early = max(0, recent - a);
        assert(length >= early && length + j + y <= q);
        t = sleepy[j][length][early][y];
      }
      sum += (x * falling[c - s][a] * t).shift(-11 * a);
    }
    return it->second = sum;
  }

  Bound tariff(int s, int p, int t, int recent, int D) {
    auto [it, inserted] = fees.try_emplace(key(s, p, t, recent, D));
    if (!inserted)
      return it->second;
    assert(s + p + D <= q && recent <= q - D);
    int on = s + p, lim = on <= 5 ? on : min(q, on <= 10 ? 10 : 11);
    Bound value;
    for (const auto &[v, j, w] : rates[s][p][t])
      value += w * dot(s, recent, D, v, j, lim);
    return it->second =
               (value * falling[D][D] * Bound::whole(1000000)).shift(320 - 11 * D).ceiling();
  }

  void apply() {
    for (int s = 0; s <= c - r; ++s)
      if (!masks[s].empty()) {
        for (int x = 0; x <= q - c; ++x)
          for (int tx = 0; tx < (x ? 4 : 1); ++tx) {
            int n = q - c - x;
            V price(sizeOf(n));
            for (const auto &[t, h, late, unit] : hot[x][tx]) {
              for (int u = 0; u <= n; ++u)
                for (int l = 0; l <= n - u; ++l)
                  if (l + h >= minimumDegree && u + t <= 25)
                    price[slot(u, l)] += unit * tariff(s, u + t, late, c + x + u - h, l + h);
            }
            for (auto [k, e, l, off, z] : masks[s]) {
              auto &row = joined[key(k, e, l, off, x, tx)][d <= 1];
              if (row.empty())
                row.resize(price.size());
              for (size_t a = 0; a < row.size(); ++a)
                row[a] += z * price[a];
            }
          }
        // Only the sparse ticket rows are common to different s.
        dots.clear();
        fees.clear();
      }
  }
};

void readGroups() {
  int count;
  cin >> count;
  for (int i = 0; i < count; ++i) {
    Group g{};
    int n, targets;
    cin >> g.c >> g.r >> g.d >> n >> targets;
    assert(cin && g.c <= q && 2 * g.r <= g.c && g.d <= 3);
    while (n--) {
      int big, k, h;
      cin >> big >> k >> h;
      assert(big < 2 && k <= q && h <= k);
      g.left[big].push_back({k, 0, h, readBound()});
    }
    while (targets--) {
      int k, e, l, off, s;
      cin >> k >> e >> l >> off >> s;
      assert(k + e + l == g.c && off <= 2 && s + g.r <= g.c);
      g.masks[s].push_back({k, e, l, off, readBound()});
    }
    g.apply();
  }
}

// A polynomial in early and late entrants with nonnegative coefficients.
struct Word {
  int k, x, y, z, tx, ty, tz;
  Key id(int off) const { return key(off, k, x, y, z, tx, ty, tz); }
};
struct Digit {
  int e, l;
  Bound w;
};
using Digits = vector<Digit>;
struct Entry {
  int h, s, t;
  Bound w;
};
using Terms = vector<Entry>;
struct Poly {
  V a;
  int n = 0;
  explicit Poly(Bound z) : a(sizeOf(q)) { a[0] = z; }
  void push(int E, int L) {
    assert(n < q);
    Bound e = Bound::whole(E), l = Bound::whole(L);
    for (int t = n; t >= 0; --t)
      for (int j = 0; j <= t; ++j)
        if (Bound x = a[slot(t - j, j)]) {
          if (e)
            a[slot(t - j + 1, j)] += x * e;
          if (l)
            a[slot(t - j, j + 1)] += x * l;
        }
    ++n;
  }
  void add(const Poly &other) {
    n = max(n, other.n);
    for (int i = 0; i < sizeOf(other.n); ++i)
      a[i] += other.a[i];
  }
  Digits row() const {
    Digits out;
    for (int t = 0; t <= n; ++t)
      for (int l = 0; l <= t; ++l)
        if (Bound x = a[slot(t - l, l)])
          out.push_back({t - l, l, x});
    return out;
  }
};
Terms terms[5][3][N][N][N];
Bound base[N][N][N];
unordered_map<Key, Bound> finalCache;
struct Run {
  int widthId;
  int den[8], num[8];
  unordered_map<Key, Digits> inputs;
  array<unordered_map<Key, Bound>, 7> states, blocks;
  Run(int id) : widthId(id) {
    for (int b = 1; b <= 7; ++b) {
      cin >> den[b] >> num[b];
      assert(cin && den[b] > 0 && den[b] % 2048 == 0 && num[b] >= 0 &&
             num[b] <= den[b] / 2048);
      for (int k = 0; k <= q; ++k)
        for (int n = 0; n <= q - k; ++n)
          base[b][k][n] = power(Bound::whole(den[b]), q - n) *
                          power(Bound::whole(b == 1 ? 4080 : 23120), q - k - n);
    }
    assert(den[7] == 4096 && num[7] == 1);
  }
  const Digits &incoming(int b, Word w) {
    int n = q - w.k - w.x;
    Key id = key(b, n, w.y, w.z, w.ty, w.tz);
    auto [it, inserted] = inputs.try_emplace(id);
    if (!inserted)
      return it->second;
    int unit = den[b] / 2048;
    Poly p(one);
    for (int age = 2; age <= 3; ++age) {
      int count = age == 2 ? w.y : w.z, t = age == 2 ? w.ty : w.tz;
      assert(count || !t);
      for (int i = 0; i < count; ++i) {
        int a = (t == 2 && !i) ? 4 : (i < t ? 2 : 1);
        int early = age == 3 || a == 4 ? a * unit : 0;
        p.push(early, (age == 3 ? 1 : a) * unit);
      }
    }
    assert(p.n <= n);
    for (int i = w.y + w.z; i < n; ++i)
      p.push(w.z == 4 ? unit : num[b], (w.y == 4 || w.z == 4) ? unit : num[b]);
    it->second = p.row();
    return it->second;
  }

  Bound last(int off, Word w) {
    auto id = w.id(off);
    if (auto it = finalCache.find(id); it != finalCache.end())
      return it->second;
    Bound total;
    for (auto [e, l, g] : incoming(7, w)) {
      int n = q - w.k - e - l - w.x;
      if (w.k + e + l > q - minimumDegree)
        continue;
      auto it = joined.find(key(w.k, e, l, off, w.x, w.tx));
      if (it == joined.end())
        continue;
      Bound amount;
      for (int z = 0; z < 2; ++z) {
        auto &row = it->second[z];
        if (row.empty())
          continue;
        const auto &weights = cold(n, w.y, z ? w.z : 0, w.ty, z ? w.tz : 0);
        assert(weights.size() == row.size());
        for (size_t j = 0; j < row.size(); ++j)
          amount += row[j] * weights[j];
      }
      total += amount * g * base[7][w.k][e + l];
    }
    finalCache.emplace(id, total);
    return total;
  }

  Bound walk(int b, int i, Word w) {
    if (b == 7)
      return last(i, w);
    auto id = w.id(i);
    auto &table = states[b];
    if (auto it = table.find(id); it != table.end())
      return it->second;
    Bound z = line(b, 1 + i, w, incoming(b, w));
    table.emplace(id, z);
    return z;
  }
  Bound line(int b, int mode, Word w, const Digits &row) {
    auto &table = blocks[b];
    int a = b == 1 ? widthId : 4;
    Bound sum;
    for (auto [e, l, g] : row) {
      int c = w.k + e + l, rem = min(w.y, q - w.x - c);
      assert(rem >= 0);
      auto id = key(mode, w.k, w.x, w.tx, rem, rem ? w.ty : 0, e, l);
      auto it = table.find(id);
      if (it == table.end()) {
        Bound value;
        for (auto [h, s, t, v] : terms[a][mode][w.k][e][l])
          value += v * walk(b + 1, h, {s, c - s, w.x, rem, t, w.tx, rem ? w.ty : 0});
        it = table.emplace(id, value * base[b][w.k][e + l]).first;
      }
      sum += g * it->second;
    }
    return sum;
  }

  // A starting stage has its own marked prefix. Its first block uses the
  // young-state expansion, followed by ordinary tagged transitions.
  Bound stage(int b) {
    int n;
    cin >> n;
    assert(cin && n >= 0);
    Bound total;
    using Ages = array<array<Bound, 2>, N>;
    map<array<int, 5>, Ages> byYoung;
    while (n--) {
      Word w;
      cin >> w.k >> w.x >> w.y >> w.z >> w.tx >> w.ty >> w.tz;
      Bound v = readBound();
      assert(w.k + w.x + w.y + w.z <= q && w.tx <= 1 && w.ty <= 1 && w.tz <= 1);
      if (b == 7)
        total += v * last(2, w);
      else
        byYoung[{w.k, w.x, w.y, w.tx, w.ty}][w.z][w.tz] += v;
    }
    int unit = den[b] / 2048;
    for (auto &[label, marks] : byYoung) {
      auto [k, x, y, tx, ty] = label;
      int r = q - k - x - y;
      Poly p(marks[0][0]);
      for (int c = 1; c <= r; ++c) {
        p.push(num[b], num[b]);
        // Expand both possible current tags at age three.
        for (int h = 0; h < 2; ++h)
          if (auto v = marks[c][h]) {
            Poly a(v);
            for (int i = 1; i < c; ++i)
              a.push(unit, unit);
            a.push((1 + h) * unit, unit);
            p.add(a);
          }
      }
      for (int i = 0; i < y; ++i)
        p.push(0, (i < ty ? 2 : 1) * unit);
      total += line(b, 0, {k, x, y, 0, tx, ty, 0}, p.row());
    }
    return total;
  }
};

int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  cin >> q >> minimumDegree;
  assert(cin && 3 <= q && q < N && minimumDegree == (q <= 7 ? 2 : int(q <= 19)));
  makeHot();
  initTables();
  readGroups();
  int count;
  cin >> count;
  assert(cin && count > 0);
  while (count--) {
    int a, mode, k, e, l, h, s, t;
    cin >> a >> mode >> k >> e >> l >> h >> s >> t;
    assert(cin && a >= 1 && a <= 4 && mode < 3 && k + e + l <= q && s <= k + e + l && t < 4 &&
           h <= 1);
    terms[a][mode][k][e][l].push_back({h, s, t, readBound()});
  }
  for (int width = 1; width <= 3; ++width) {
    Run run(width);
    for (int b = 7; b >= 1; --b) {
      auto v = run.stage(b);
      cout << v.m << " " << v.e << "\n";
    }
  }
  int check;
  cin >> check;
  assert(cin && check == -1);
  return 0;
}
