// Integer evaluator of the grouped LatePrefixFold recurrence.
// Use Uniform2754WorkerThreePrefixFold.py for the verified alphabet header,
// input checks, rounding allowance and reproducible transition tests.
#include <algorithm>
#include <array>
#ifdef PREFIX_STANDALONE
#include "heavy_integer.hpp"
#else
#include <boost/multiprecision/cpp_int.hpp>
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error "Run this calculation with assertions enabled"
#endif

namespace prefix {
using Word = std::uint64_t;
using Wide = __uint128_t;
#ifdef PREFIX_STANDALONE
using Signed = Weight;
#else
using Weight = boost::multiprecision::checked_uint512_t;
using Signed = boost::multiprecision::checked_int256_t;
#endif
using Layer = std::unordered_map<Word, Weight>;
constexpr Word scale = Word(1) << 48;
constexpr int max_lanes = 77;
using Profiles = std::vector<Weight>;

void require(bool valid) {
  if (!valid)
    throw std::runtime_error("invalid prefix input");
}

Weight rounded(const Weight &v, int d) {
#ifdef PREFIX_STANDALONE
  return v.ceilShift(d);
#else
  return (v + ((Weight(1) << d) - 1)) >> d;
#endif
}

std::array<std::array<Wide, max_lanes + 1>, max_lanes + 1> choose{};
void init_choose() {
  for (int n = 0; n <= max_lanes; ++n) {
    choose[n][0] = 1;
    for (int i = 1; i <= n; ++i)
      choose[n][i] = choose[n - 1][i - 1] + choose[n - 1][i];
  }
}

// Sorted strings of nonzero base-16 digits, smallest digit first.
int length(Word a) { return a ? 16 - __builtin_clzll(a) / 4 : 0; }
Word insert(Word a, int digit) {
  int pos = 0;
  while (((a >> pos) & 15) && int((a >> pos) & 15) < digit)
    pos += 4;
  Word low = (Word(1) << pos) - 1;
  return (a & low) | (Word(digit) << pos) | ((a & ~low) << 4);
}
Word merge(Word a, Word b) {
  for (; b; b >>= 4)
    a = insert(a, b & 15);
  return a;
}

struct Bank {
  struct Row {
    int count;
    std::array<int, 16> below;
  };
  int size;
  std::vector<Row> rows;
  std::unordered_map<Word, Word> cache;

  void read(int alphabet) {
    size = alphabet;
    int n = 0;
    std::cin >> n;
    require(0 < n && n <= size);
    rows.resize(n);
    int total = 0;
    for (auto &row : rows) {
      std::cin >> row.count;
      require(0 < row.count && row.count <= size);
      total += row.count;
      for (int &v : row.below) {
        std::cin >> v;
        require(0 <= v && v <= size);
      }
      require(row.below[0] == size);
    }
    require(std::cin.good() && total == size);
  }

  Word quote(Word masks, int fail) {
    if (!masks)
      return scale;
    auto [it, fresh] = cache.try_emplace(masks * 16 + fail);
    if (!fresh)
      return it->second;
    int required = 0;
    Signed den = size;
    for (Word a = masks; a; a >>= 4) {
      required |= a & 15;
      den *= size;
    }
    required &= ~fail;
    Signed sum = 0;
#ifdef PREFIX_STANDALONE
    Weight negative;
#endif
    for (int s = 0; s < 16; ++s) {
      if ((s & required) != s)
        continue;
      Signed term = 0;
      for (const Row &z : rows) {
        Signed v = z.count;
        for (Word a = masks; a && v; a >>= 4)
          v *= z.below[a & (s | fail)];
        term += v;
      }
#ifdef PREFIX_STANDALONE
      (__builtin_parity(s) ? negative : sum) += term;
#else
      sum += __builtin_parity(s) ? -term : term;
#endif
    }
#ifdef PREFIX_STANDALONE
    return it->second = scaledQuote(sum - negative, den);
#else
    assert(0 <= sum && sum <= den);
    return it->second = ((sum * scale + den - 1) / den).convert_to<Word>();
#endif
  }
};

std::array<Bank, 4> banks;

Word point(int u, int date, int dist, bool virgin) {
  Word d = Word(1) << date;
  Word width = u * d;
  Word off = width - d;
  Word hits = width > Word(dist) ? (width + 2048) / 2049 - d / 2049 : 0;
  Word rate = (Wide(hits) * scale + off - 1) / off;
  if (!virgin && date >= 9) {
    int power = dist == 2049 ? 11 : dist == 1024 ? 10 : 9;
    rate = std::max(rate, scale >> power);
  }
  assert(rate <= scale / 512);
  return rate;
}

struct Marks {
  Word active = 0, retired = 0;
  Word code() const {
    int h = length(active);
    assert(h + length(retired) <= 9);
    return ((active | (retired << (4 * h))) << 4) + h;
  }
  static Marks unpack(Word code) {
    int bits = 4 * (code & 15);
    require(bits <= 36);
    code >>= 4;
    require(4 * length(code) >= bits);
    return {code & ((Word(1) << bits) - 1), code >> bits};
  }
  Marks retain(int subset) const {
    Marks out{0, retired};
    for (Word a = active; a; a >>= 4, subset >>= 1) {
      Word &list = subset & 1 ? out.active : out.retired;
      list = insert(list, a & 15);
    }
    return out;
  }
};

Word pack(int center, int count, int pending, int flags, int group,
          Marks m = {}) {
  assert(center + 2 * pending <= count && count <= max_lanes &&
         length(m.active) <= center);
  return m.code() * (Word(1) << 24) + Word(center) * 65536 + group * 8192 +
         pending * 4096 + count * 16 + flags;
}

struct Task {
  int u, n, j, block, start;
  bool centers;
  Task(int width, int lanes, int last, bool keepCenters)
      : u(width), n(lanes), j(last), centers(keepCenters) {
    require((u == 16 || u == 32 || u == 64) && n >= 29 && n <= max_lanes &&
            26 <= j && j <= 43);
    block = j - j % 4;
    start = block - (j % 4 < 2 ? 12 : 8);
  }

  int columns() const { return 8 * (n + 1) * (centers ? n + 1 : 1); }

  Layer initial() const {
    Layer layer;
    Weight v = 1;
    int d = n * __builtin_ctz(u) - 256;
    for (int k = n; k >= 0; --k) {
      Weight num = v * choose[n][k];
      layer.emplace(pack(k, k, 0, 0, 0), d > 0 ? rounded(num, d) : num << (-d));
      if (k)
        v *= u - 1;
    }
    return layer;
  }
};

// Slot classes and ordinary rates are fixed before splitting the marks.
// Precompute the at most ten activation moves, omitting the common
// thinning, pending-mode and block factors.
enum class Test { Skip, Old, Leave, Join };
struct Activation {
  Test test;
  int added, power;
  Wide rate;
  bool pair;
};

struct Date {
  const Task &row;
  int t, age, bit, flag;
  bool last, close;
  Bank &bank;
  Word ordinary[4], untouched[4];
  Date(const Task &r, int now)
      : row(r), t(now), age(t < r.start ? t : t - r.start), bit(1 << (t % 4)),
        flag(1 << (std::max(0, t + 12 - r.block) / 4)), last(t == r.j),
        close(last || t % 4 == 3), bank(banks[t < 4    ? 0
                                              : t < 8  ? 1
                                              : t < 32 ? 2
                                                       : 3]) {
    const int distance[] = {2049, 1024, 1024, 1023};
    for (int i = 0; i < 4; i++) {
      ordinary[i] = point(r.u, t + (i >= 2), distance[i], false);
      untouched[i] = point(r.u, t + (i >= 2), distance[i], true);
    }
  }

  // Final profile sums are linear in the collected weight.
  void finish(Profiles &out, int r, int center, int flags,
              const Weight &v) const {
    require(0 <= center && center <= r && r <= row.n);
    int index = r + (row.centers ? (row.n + 1) * center : 0);
    int base = int(center || (flags & 8)) + bool(flags & 4);
    int hi = base + bool(flags & 2);
    for (int h = std::min(r, row.j == row.block ? hi : base);
         h <= std::min(r, hi); ++h) {
      out[8 * index + 2 * h] += v;
      if (row.j == row.block && (flags & 1) && h < r)
        out[8 * index + 2 * h + 1] += v;
    }
  }

  void advance(Word id, const Weight &mass, Layer &next, Profiles &out) const {
    const int k = (id >> 16) & 255, p = (id >> 12) & 1, f = id & 15;
    int g = (id >> 13) & 7, r = (id >> 4) & 255;
    const int busy = k + 2 * p;
    const Marks old = Marks::unpack(id >> 24);
    const int marked = length(old.active);
    assert(busy <= r && r <= row.n && marked <= k);
    if (t == row.start) {
      g = std::min(7, (r - busy + 1) / 2);
      r = busy;
    }
    const int slots[2] = {r - busy, row.n - r};
    const bool rebate = t + 8 >= row.j && !(f & flag);
    const int stale = g == 7 ? row.n : 2 * g;
    auto total = [&](int a, int rate, int count) -> Word {
      int ordinary_count = !a              ? count
                           : t < row.start ? 0
                                           : std::min(count, stale);
      return ordinary_count * ordinary[rate] +
             (count - ordinary_count) * untouched[rate];
    };
    std::array<Activation, 10> actions;
    int size = 0;
    if (!last)
      for (int a : {0, 1}) {
        if (slots[a] == 0)
          continue;
        if (a || age >= 9) {
          Word near = total(a, 0, slots[a]), far = total(a, 1, slots[a]);
          actions[size++] = {Test::Skip, a, 49, near + far, false};
          actions[size++] = {Test::Leave, a, 48 + (rebate && !p), far, false};
          actions[size++] = {Test::Join, a, 49, near, false};
        }
        if (a || age >= 8)
          for (int c : {0, 1}) {
            int remaining = slots[c] - (a == c);
            if (remaining > 0 && (c || age >= 8)) {
              Wide mult = Wide(total(a, 2, slots[a])) * total(c, 3, remaining);
              actions[size++] = {Test::Skip, a + c, 96, mult, true};
            }
          }
      }

    // At close, retirement status disappears from the price.
    // Old is used only when every marked lane survived.
    const int test_count = 4;
    std::array<Word, test_count> price{};
    auto change = [&](Marks m, Test check) {
      if (check == Test::Leave)
        m.retired = insert(m.retired, bit);
      if (check == Test::Join)
        m.active = insert(m.active, bit);
      if (check == Test::Old && k <= 3) {
        Word result = 0;
        for (int l = 0; l < k; l++) {
          result = insert(result, bit | (m.active & 15));
          m.active >>= 4;
        }
        m.active = result;
      }
      return m;
    };
    if (close) {
      for (auto check : {Test::Skip, Test::Old, Test::Join}) {
        if (last && check == Test::Join)
          continue;
        Marks m = change(old, check);
        price[int(check)] =
            bank.quote(merge(m.active, m.retired), last ? bit : 0);
      }
      price[int(Test::Leave)] = price[int(Test::Join)];
    }

    const int subsets = 1 << marked, anon = k - marked;
    for (int keep = last ? subsets - 1 : 0; keep < subsets; ++keep) {
      const Marks split = old.retain(keep);
      const int live = length(split.active);
      std::array<Marks, test_count> dest{};
      if (!close)
        for (auto check : {Test::Skip, Test::Old, Test::Leave, Test::Join})
          dest[int(check)] = change(split, check);
      for (int a = last ? anon : 0; a <= anon; a++) {
        int i = a + live;
        Weight chunk = mass * choose[anon][a];
        for (int mode = 0; mode < (p ? 3 : 1); mode++) {
          bool serves = p && mode == 0;
          int factor = !p ? 4 : serves ? (rebate ? 3 : 12) : (rebate ? 1 : 3);
          int center = i + (mode == 2);
          Weight base = chunk * factor;
          auto emit = [&](Test test, int add, bool pair, bool fresh, Wide rate,
                          int power) {
            if (!rate)
              return;
            int flags = f;
            if (t >= row.start &&
                (p || test == Test::Leave || (t >= row.block && (k || fresh))))
              flags |= flag;
            Weight value = base * rate;
            if (close)
              value *= price[int(test)];
            value = rounded(value, k + 2 + power + (close ? 48 : 0));
            if (!value)
              return;
            int s = center + (test == Test::Join);
            if (last)
              finish(out, r + add, s, flags, value);
            else
              next[pack(s, r + add, pair, flags, g, dest[int(test)])] += value;
          };
          if (last || serves || k) {
            bool test = last || (!serves && k == i);
            emit(test ? Test::Old : Test::Skip, 0, false, false, 1, 0);
          }
          for (int l = 0; l < size; l++) {
            const auto &m = actions[l];
            if (m.pair && i != k)
              continue;
            emit(m.test, m.added, m.pair, true, m.rate, m.power);
          }
        }
      }
    }
  }
};

void profiles(const Profiles &out) {
  for (const Weight &v : out)
    std::cout << v << ' ';
}
void run(const Task &row, int cut) {
  require(cut >= 0 && cut <= 256);
  Layer current = row.initial(), next;
  Profiles out(row.columns());
  const Weight threshold = Weight(1) << cut;
  for (int t = 0; t <= row.j; t++) {
    Date date(row, t);
    next.clear();
    Weight drop = 0;
    const Weight limit = Weight(1) << (257 + t);
    for (const auto &[id, w] : current) {
      require(w < limit);
      if (w < threshold)
        drop += w * ((id & 4096) ? 5 : 1);
      else
        date.advance(id, w, next, out);
    }
    require(drop < limit);
    std::cout << drop << ' ';
    current.swap(next);
  }
  profiles(out);
}

// One initial layer or one transition, used by the independent checks.
void probe(const Task &row, int t) {
  require(-1 <= t && t <= row.j);
  Layer result;
  if (t < 0)
    result = row.initial();
  else {
    Word id;
    Weight mass;
    require(bool(std::cin >> id >> mass));
    int k = (id >> 16) & 255, r = (id >> 4) & 255;
    require(k + 2 * ((id >> 12) & 1) <= Word(r) && r <= row.n &&
            mass < (Weight(1) << (257 + t)));
    Marks m = Marks::unpack(id >> 24);
    require(length(m.active) <= k &&
            length(m.active) + length(m.retired) <= 3 * (t % 4));
    for (Word v : {m.active, m.retired}) {
      int prev = 1;
      for (; v; v >>= 4) {
        int digit = v & 15;
        require(prev <= digit && digit < (1 << (t % 4)));
        prev = digit;
      }
    }
    Profiles out(row.columns());
    Date(row, t).advance(id, mass, result, out);
    if (t == row.j) {
      profiles(out);
      return;
    }
  }
  std::cout << result.size();
  for (const auto &[key, v] : result)
    std::cout << ' ' << key << ' ' << v;
}
} // namespace prefix

int main() {
  using namespace prefix;
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  init_choose();
  constexpr int sizes[] = {255, 255, 1445, 2025};
  for (int i = 0; i < 4; i++)
    banks[i].read(sizes[i]);
  char kind;
  while (std::cin >> kind) {
    int u, n, j, parameter;
    require(bool(std::cin >> u >> n >> j >> parameter));
    // Lowercase operations retain the center count in the final profile.
    Task row(u, n, j, kind == 'r' || kind == 't');
    if (kind == 'R' || kind == 'r')
      run(row, parameter);
    else if (kind == 'T' || kind == 't')
      probe(row, parameter);
    else
      throw std::runtime_error("unknown prefix operation");
    std::cout << std::endl;
  }
  return std::cin.eof() ? 0 : 1;
}
