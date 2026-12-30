// Forward sums for the three natural Walk bills at one load.
// Use HighWalk's source format and integer upper arithmetic. In particular,
// Group::rows builds the same overlap coefficients. The ordinary and
// terminal admission rules below use Paired.Duty.RefinedGate instead.
#define main separate_stage_replay
#include "Uniform2754WorkerThreeHighWalk.cpp"
#undef main

namespace bill {
// Right includes the last rank, hot shifts and the terminal price.
using Columns = array<V, 16>;
Columns rightTable[N][N][N];
Bound basis[N][N][N];
Bound fee[N][N][N][N];

void prepare() {
  for (int n = 0; n <= q; ++n)
    for (int young = 0; young <= n; ++young)
      for (int a = 0; a <= n - young; ++a)
        for (int b = 0; b <= young; ++b)
          basis[n][young][a + b] +=
              (chooseN[n - young][a] * chooseN[young][b]).shift(-11 * a - 8 * b);

  for (int s = 0; s <= q; ++s)
    for (int p = 0; p <= q - s; ++p)
      for (int t = 0; t <= p; ++t) {
        int on = s + p;
        for (auto [v, j, w] : rates[s][p][t]) {
          V &r = rightTable[s][p][t][v];
          if (r.empty())
            r.resize(q - on + 1);
          // The last price at j >= 6 is the unit at index zero.
          if (j == 6)
            r[0] += w;
          else
            for (int i = 0; i <= q - on; ++i)
              r[i] += w * sleepy[j][on - j][on - j][i];
        }
      }
}

struct Panel : Group {
  // All fresh counts for a fixed s enter a single polynomial.
  V leftPolynomial(int s, int v, int limit, int D) {
    int a = c - s;
    V out(D + a + 1);
    for (const auto &[j, y, w] : rows(v, limit, D)) {
      if (j > a)
        continue;
      Bound z = (w * falling[a][j]).shift(-11 * j);
      for (int i = 0; i <= a - j; ++i)
        out[y + i] += (z * chooseN[a - j][i]).shift(-8 * i);
    }
    while (!out.empty() && !out.back())
      out.pop_back();
    return out;
  }

  // Fold each left polynomial against the matching right column.
  // The remaining low and hot factors depend on L and l alone.
  void prices(int s) {
    int n = q - c;
    const Bound unit = Bound::whole(1000000).shift(320);
    map<Pair, V> saved;
    for (int p = 0; p <= min(25, n); ++p) {
      int on = s + p, lim = on <= 5 ? on : min(q, on <= 10 ? 10 : 11);
      for (int D = minimumDegree; D <= n - p; ++D) {
        int L = n - p - D;
        const V *coeff[16];
        for (int v = 0; v < 16; ++v) {
          int limit = (v == 4 || v == 8) ? lim : 0;
          auto [it, inserted] = saved.try_emplace(Pair{12 * v + limit, D});
          if (inserted)
            it->second = leftPolynomial(s, v, limit, D);
          coeff[v] = &it->second;
        }
        Bound mult = (unit * falling[D][D]).shift(-11 * D);
        for (int t = 0; t <= p; ++t) {
          Bound sum[N]{};
          for (int v = 0; v < 16; ++v) {
            const V &a = *coeff[v], &b = rightTable[s][p][t][v];
            if (b.empty() || a.empty())
              continue;
            assert(a.size() + L <= b.size());
            for (size_t y = 0; y < a.size(); ++y)
              if (a[y])
                for (int i = 0; i <= L; ++i)
                  sum[i] += a[y] * b[y + i];
          }
          for (int l = 0; l <= L; ++l) {
            Bound z;
            for (int i = 0; i <= L; ++i)
              z += sum[i] * basis[L][l][i];
            fee[p][t][D][l] = (mult * z).ceiling();
          }
        }
      }
    }
  }

  // Keep the tariff ceiling inside the hot and cold sums.
  void accumulate() {
    for (int s = 0; s <= c - r; ++s) {
      if (masks[s].empty())
        continue;
      prices(s);
      for (int x = 0; x <= q - c; ++x) {
        int n = q - c - x;
        for (int tx = 0; tx < (x ? 4 : 1); ++tx) {
          V row(sizeOf(n));
          for (auto [t, h, late, unit] : hot[x][tx]) {
            int l = x - t - h;
            for (int u = 0; u <= min(n, 25 - t); ++u)
              for (int a = max(0, minimumDegree - h); a <= n - u; ++a)
                row[slot(u, a)] += unit * fee[u + t][late][a + h][l];
          }
          for (auto [k, e, l, off, z] : masks[s]) {
            V &dest = joined[key(k, e, l, off, x, tx)][d <= 1];
            if (dest.empty())
              dest.resize(row.size());
            assert(row.size() == dest.size());
            for (size_t a = 0; a < row.size(); ++a)
              dest[a] += z * row[a];
          }
        }
      }
    }
  }
};

void readPanels() {
  int count;
  cin >> count;
  assert(cin && count > 0);
  for (int i = 0; i < count; ++i) {
    Panel g{};
    int n, targets;
    cin >> g.c >> g.r >> g.d >> n >> targets;
    assert(cin && 0 <= g.c && g.c <= q && 0 <= g.r && g.r <= g.c / 2 && 0 <= g.d && g.d <= 3 &&
           n > 0 && targets > 0);
    while (n--) {
      int big, k, h;
      cin >> big >> k >> h;
      assert(cin && 0 <= big && big <= int(q > 12) && minimumDegree <= k && k <= q - g.c &&
             0 <= h && h <= k);
      g.left[big].push_back({k, 0, h, readBound()});
    }
    while (targets--) {
      int k, e, l, off, s;
      cin >> k >> e >> l >> off >> s;
      assert(cin && 0 <= k && k <= q && 0 <= e && e <= q && 0 <= l && l <= q && k + e + l == g.c &&
             0 <= off && off <= 2 && 0 <= s && s <= g.c - g.r);
      g.masks[s].push_back({k, e, l, off, readBound()});
    }
    g.accumulate();
  }
}

int tags(int age) { return age ? 4 : 1; }
int startAt[N][N][N][N];
int stateCount;

void indexStates() {
  stateCount = 0;
  for (int k = 0; k <= q; ++k)
    for (int x = 0; x <= q - k; ++x)
      for (int y = 0; y <= q - k - x; ++y)
        for (int z = 0; z <= q - k - x - y; ++z) {
          startAt[k][x][y][z] = stateCount;
          stateCount += 2 * tags(x) * tags(y) * tags(z);
        }
}

bool valid(Word w) {
  return 0 <= w.k && w.k <= q && 0 <= w.x && w.x <= q && 0 <= w.y && w.y <= q && 0 <= w.z &&
         w.z <= q && w.k + w.x + w.y + w.z <= q && 0 <= w.tx && w.tx < tags(w.x) && 0 <= w.ty &&
         w.ty < tags(w.y) && 0 <= w.tz && w.tz < tags(w.z);
}

int index(Word w) {
  assert(valid(w));
  return startAt[w.k][w.x][w.y][w.z] + 2 * (w.tx + tags(w.x) * (w.ty + tags(w.y) * w.tz));
}

struct Width : Run {
  using Ages = array<array<Bound, 2>, N>;
  map<array<int, 5>, Ages> start[N];
  vector<pair<Word, Bound>> direct;
  Bound factor = one;
  V mass; // Indexed by window, then incoming bit. The seen bit is true.

  explicit Width(int a) : Run(a), mass(stateCount) {
    // The source streams are stored in descending order.
    for (int b = 7; b >= 1; --b) {
      int n;
      cin >> n;
      assert(cin && n >= 0);
      while (n--) {
        Word w;
        cin >> w.k >> w.x >> w.y >> w.z >> w.tx >> w.ty >> w.tz;
        assert(cin && valid(w) && w.tx <= 1 && w.ty <= 1 && w.tz <= 1);
        Bound v = readBound();
        if (b == 7)
          direct.emplace_back(w, v);
        else
          start[b][{w.k, w.x, w.y, w.tx, w.ty}][w.z][w.tz] += v;
      }
    }
  }

  const Digits &refined(int b, Word w) {
    int n = q - w.k - w.x;
    Key id = key(b, n, w.y, w.z, w.ty, w.tz);
    auto [it, inserted] = inputs.try_emplace(id);
    if (!inserted)
      return it->second;
    // Paired.Duty.RefinedGate.integerBlock uses erased tags, trim and plain
    // spares. A tag three leaves one weight four and no weight two.
    int unit = den[b] / 2048;
    Poly p(one);
    for (int age = 2; age <= 3; ++age) {
      int count = age == 2 ? w.y : w.z, t = age == 2 ? w.ty : w.tz;
      assert(count || !t);
      for (int i = 0; i < count; ++i) {
        int a = (t >= 2 && !i) ? 4 : ((t != 3 && i < t) ? 2 : 1);
        int early = age == 3 || a == 4 ? a * unit : 0;
        p.push(early, (age == 3 ? 1 : a) * unit);
      }
    }
    assert(p.n <= n);
    for (int i = w.y + w.z; i < n; ++i)
      p.push(num[b], num[b]);
    it->second = p.row();
    return it->second;
  }

  // rowWeight reads the same refined polynomial at block seven.
  // Its scale is independent of the width, so cache across all three.
  Bound terminal(int off, Word w) {
    auto id = w.id(off);
    if (auto it = finalCache.find(id); it != finalCache.end())
      return it->second;
    Bound total;
    for (auto [e, l, g] : refined(7, w)) {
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

  // Horner sum over the oldest prescribed age. Young tags are bits.
  Digits young(int b, int r, int y, int ty, const Ages &a) {
    int u = den[b] / 2048;
    Poly p(a[0][0]);
    for (int z = 1; z <= r; ++z) {
      p.push(num[b], num[b]);
      for (int h = 0; h < 2; ++h)
        if (Bound v = a[z][h]) {
          Poly part(v);
          for (int j = 1; j < z; ++j)
            part.push(u, u);
          part.push((1 + h) * u, u);
          p.add(part);
        }
    }
    for (int i = 0; i < y; ++i)
      p.push(0, (i < ty ? 2 : 1) * u);
    return p.row();
  }

  void step(int b) {
    V next(stateCount);
    int a = b == 1 ? widthId : 4;
    for (int n = 0; n <= q; ++n) {
      int size = sizeOf(n);
      V panel((n + 1) * 4 * size * 3);
      // Each panel fixes k,x,tx. Sum away z,tz and all y giving
      // the same surviving count and tag before the rank action.
      for (int k = 0; k <= q - n; ++k) {
        int x = q - n - k;
        for (int tx = 0; tx < tags(x); ++tx) {
          fill(panel.begin(), panel.end(), Bound{});
          auto add = [&](int mode, int y, int ty, const Digits &row, Bound w) {
            for (const auto &[e, l, v] : row) {
              int rem = min(y, n - e - l);
              int id = 4 * rem + (rem ? ty : 0);
              panel[3 * (size * id + slot(e, l)) + mode] += w * v;
            }
          };
          for (int y = 0; y <= n; ++y)
            for (int ty = 0; ty < tags(y); ++ty) {
              auto it = start[b].find({k, x, y, tx, ty});
              if (it != start[b].end())
                add(0, y, ty, young(b, n - y, y, ty, it->second), factor);
              if (b == 1)
                continue;
              for (int z = 0; z <= n - y; ++z)
                for (int tz = 0; tz < tags(z); ++tz) {
                  Word w{k, x, y, z, tx, ty, tz};
                  int idx = index(w);
                  if (!mass[idx] && !mass[idx + 1])
                    continue;
                  const Digits &row = refined(b, w);
                  if (mass[idx])
                    add(1, y, ty, row, mass[idx]);
                  if (mass[idx + 1])
                    add(2, y, ty, row, mass[idx + 1]);
                }
            }
          for (int rem = 0; rem <= n; ++rem)
            for (int tr = 0; tr < tags(rem); ++tr)
              for (int r = 0; r <= n - rem; ++r)
                for (int l = 0; l <= r; ++l) {
                  int e = r - l, c = k + r;
                  int at = 3 * (size * (4 * rem + tr) + slot(e, l));
                  for (int mode = 0; mode < 3; ++mode) {
                    if (!panel[at + mode])
                      continue;
                    Bound z = panel[at + mode] * base[b][k][r];
                    for (const auto &[h, s, t, v] : terms[a][mode][k][e][l]) {
                      int i = index({s, c - s, x, rem, t, tx, tr}) + h;
                      next[i] += z * v;
                    }
                  }
                }
        }
      }
      inputs.clear();
    }
    mass.swap(next);
    start[b].clear();
    // factor = deck(1) / deck(b) at the start of the step.
    factor = factor * power(Bound::whole(den[b]), q) *
             power(Bound::whole(b == 1 ? 4080 : 23120), q + 1).shift(3);
  }

  Bound evaluate() {
    for (int b = 1; b <= 6; ++b)
      step(b);
    Bound total;
    for (const auto &[w, v] : direct)
      total += factor * v * terminal(2, w);
    for (int k = 0; k <= q; ++k)
      for (int x = 0; x <= q - k; ++x)
        for (int y = 0; y <= q - k - x; ++y)
          for (int z = 0; z <= q - k - x - y; ++z)
            for (int tx = 0; tx < tags(x); ++tx)
              for (int ty = 0; ty < tags(y); ++ty)
                for (int tz = 0; tz < tags(z); ++tz) {
                  Word w{k, x, y, z, tx, ty, tz};
                  int idx = index(w);
                  for (int b = 0; b <= 1; ++b)
                    if (Bound v = mass[idx + b])
                      total += v * terminal(b, w);
                }
    return total;
  }
};
} // namespace bill

int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  cin >> q >> minimumDegree;
  assert(cin && 6 <= q && q <= 28 && minimumDegree == (q <= 7 ? 2 : int(q <= 19)));
  makeHot();
  initTables();
  bill::prepare();

  bill::readPanels();

  int count;
  cin >> count;
  assert(cin && count > 0);
  while (count--) {
    int a, mode, k, e, l, h, s, t;
    cin >> a >> mode >> k >> e >> l >> h >> s >> t;
    assert(cin && a >= 1 && a <= 4 && 0 <= mode && mode < 3 && (a == 4 || mode == 0) && 0 <= k &&
           k <= q && 0 <= e && e <= q && 0 <= l && l <= q && k + e + l <= q && 0 <= s &&
           s <= k + e + l && 0 <= t && t < 4 && (s < k + e + l || !t) && 0 <= h && h <= 1);
    terms[a][mode][k][e][l].push_back({h, s, t, readBound()});
  }
  bill::indexStates();

  for (int width = 1; width <= 3; ++width) {
    bill::Width run(width);
    Bound z = run.evaluate();
    cout << z.m << " " << z.e << "\n";
  }
  int check;
  cin >> check;
  assert(cin && check == -1);
  cin >> ws;
  assert(cin.eof());
  return 0;
}
