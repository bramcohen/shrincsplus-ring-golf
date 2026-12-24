// Upward dyadic arithmetic for the two sides of a longest gap.
// For the input format, recurrence and proof see
// Uniform2754WorkerThreePartial.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr int N = 2048, W = N + 1, Q = 32;
constexpr U unit = U(1) << Q;

static U up(Wide a, U d) {
  Wide z = (a + d - 1) / d;
  assert(z <= std::numeric_limits<U>::max());
  return U(z);
}

// A nonzero value is m * 2^e with 2^62 <= m < 2^63.
struct Dyadic {
  U m = 0;
  int e = 0;

  static Dyadic fixed(U v) {
    assert(v && v < (U(1) << 63));
    int shift = __builtin_clzll(v) - 1;
    return {v << shift, -Q - shift};
  }

  static Dyadic normalize(U v, int exp) {
    if (v >> 63)
      return {(v >> 1) + (v & 1), exp + 1};
    return {v, exp};
  }
};

static Dyadic operator+(Dyadic x, Dyadic y) {
  if (!x.m)
    return y;
  if (!y.m)
    return x;
  if (x.e < y.e)
    std::swap(x, y);
  // A positive addend shifted by 63 bits or more rounds up to one.
  int d = std::min(63, x.e - y.e);
  U z = (y.m + ((U(1) << d) - 1)) >> d;
  return Dyadic::normalize(x.m + z, x.e);
}

static Dyadic operator*(Dyadic x, Dyadic y) {
  if (!x.m || !y.m)
    return {};
  Wide p = Wide(x.m) * y.m;
  int d = 62 + int(p >> 125);
  return Dyadic::normalize(U((p + ((Wide(1) << d) - 1)) >> d), x.e + y.e + d);
}

constexpr int levels = 11;
using Bonuses = std::array<U, levels>;
using Gains = std::array<std::array<U, W>, levels>;

// Count the full cycles and the remaining arc separately. The two
// extreme positions carry half the width of an interior position.
static Gains gains(int L, const Bonuses &b) {
  Gains g;
  for (int i = 0; i < levels; i++) {
    int width = N >> i;
    for (int delta = 0; delta < W; delta++) {
      U value = unit;
      for (int d = 0; d < 10 && (L << (d + 1)) <= 1024; d++) {
        int count = L << d;
        int length = width << d;
        int start = ((delta << d) + W - 1024) % W;
        int full = length / W, rest = length % W;
        int end = start + rest;
        int both = full * 2 + (start == 0 && rest > 0) + (end > W) +
                   (start <= count && count < end) + (end > W + count);
        int all = full * (count + 1) +
                  std::max(0, std::min(count + 1, end) - start) +
                  std::min(count + 1, std::max(0, end - W));
        assert(0 <= both && both <= all && all <= length);
        U num = U(all - both) * b[d] + U(both) * b[d + 1];
        value += (num + length - 1) / length;
      }
      g[i][delta] = value;
    }
  }
  return g;
}

// The unclipped interval with right endpoint b < N is unique.
// Its radius is the lowest set bit of b and its left endpoint may be negative.
struct Tile {
  int i, lo, first;
  U fee;
  Tile(int b, int L, int p) {
    int r = b & -b;
    i = 10 - __builtin_ctz(unsigned(r));
    lo = b - 2 * r;
    first = std::max(0, lo - L);
    int x = (b / r - 1) / 2;
    int d = std::min(x, 1024 - x);
    int shift = d ? 32 - __builtin_clz(unsigned(d)) : 0;
    int alias = std::max(24, 2 << shift);
    int edge = i < 10 && x == 0 ? std::max(24, r) : r;
    int num = p * alias + (i == 10 && d < 512 ? 1000 : 0);
    fee = up(Wide(num) * edge * unit, U(1000) * alias * r);
  }
};

static Dyadic solve(int L, int p, const Bonuses &bonus, bool audit) {
  const int last = N - L;
  auto g = gains(L, bonus);
  const Dyadic one = Dyadic::fixed(unit);
  std::vector<Tile> tiles;
  tiles.reserve(last + 1);
  tiles.emplace_back(1, L, p); // sentinel, representing an empty side
  std::vector<int> begin(last + 1);
  int size = 0;
  for (int b = 1; b <= last; b++) {
    tiles.emplace_back(b, L, p);
    begin[b] = size - tiles[b].first;
    size = begin[b] + b;
  }
  std::vector<Dyadic> table(size), side(last + 1);
  side[0] = one;
  for (int y = 1; y <= last; y++) {
    for (int b = 1; b <= y; b++) {
      const auto &t = tiles[b];
      auto boost = g[t.i][(t.lo - y + 2 * W) % W];
      Dyadic w = Dyadic::fixed(up(Wide(t.fee) * boost, unit));
      int a = t.first;
      if (!a) {
        std::fill(table.begin() + begin[b], table.begin() + begin[b] + b, w);
        continue;
      }
      // table[begin[b]+r] stores the sum with prior endpoint <= r.
      // Minimality forces the endpoint before r to be strictly below a.
      Dyadic total{};
      for (int r = a; r < b; r++) {
        if (tiles[r].first < a)
          total = total + table[begin[r] + a - 1];
        table[begin[b] + r] = total * w;
      }
    }
    side[y] = table[begin[y] + y - 1];
  }
  if (audit) {
    // The companion checker uses explicit paths and an independent count
    // of reachable slots. Return small prefixes before the convolution.
    for (int y = 0; y <= 32; y++)
      std::cout << side[y].m << ' ' << side[y].e << '\n';
    for (const auto &layer : g) {
      for (U v : layer)
        std::cout << v << ' ';
      std::cout << '\n';
    }
  }
  Dyadic result{};
  for (int y = 0; y <= last; y++)
    result = result + side[y] * side[last - y];
  return result;
}

int main(int argc, char **argv) {
  bool audit = argc == 2 && std::string_view(argv[1]) == "--audit";
  if (argc != 1 && !audit)
    return 1;
  int length, p;
  while (std::cin >> std::ws &&
         std::cin.peek() != std::char_traits<char>::eof()) {
    if (!(std::cin >> length >> p))
      return 1;
    if (length < 1 || length > 96 || p < 1 || p > 1000)
      return 1;
    Bonuses b;
    for (auto &x : b)
      if (!(std::cin >> x) || x > U(1024) * unit)
        return 1;
    auto cost = solve(length, p, b, audit);
    std::cout << length << ' ' << p << ' ' << cost.m << ' ' << cost.e << '\n'
              << std::flush;
  }
  return std::cin.eof() && std::cout ? 0 : 1;
}
