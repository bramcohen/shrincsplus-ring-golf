// Integer bin counts from the exact profiles in Uniform2754WorkerThreeProduct.py.
#include <array>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <tuple>

#ifdef NDEBUG
#error "Run with checks enabled"
#endif

namespace {
using Z = mpz_class;
using Codes = std::array<unsigned, 13>;
constexpr int maxActive = 8;
constexpr int stride = 256;
constexpr int lanes = 16;
using Poly = std::array<std::array<Z, maxActive + 1>, maxActive + 1>;
using Key = std::tuple<int, int, int>;
struct Totals {
  Poly all{}, full{};
};

// For each send, increment the interpolation bin by one. Products of this
// polynomial at B = 2^256 are exact integers, even during cancellation.
void accumulate(Z &dest, const Z &src, unsigned all, unsigned sends) {
  assert(sends <= all);
  mpz_addmul_ui(dest.get_mpz_t(), src.get_mpz_t(), all - sends);
  if (sends)
    dest += (src * sends) << stride;
}

void multiply(Poly &p, int degree, const unsigned *v,
              const unsigned *send = nullptr) {
  for (int a = degree + 1; a >= 0; --a) {
    for (int b = degree + 1 - a; b >= 0; --b) {
      auto &x = p[a][b];
      x *= v[2];
      if (a)
        accumulate(x, p[a - 1][b], v[0], send ? send[0] : 0);
      if (b)
        accumulate(x, p[a][b - 1], v[1], send ? send[1] : 0);
    }
  }
}

std::map<Codes, Z> profiles(int id, int mask, int radix) {
  int h, n, m, count;
  std::cin >> h >> n >> m >> count;
  assert(std::cin && h == id && n == radix && m == mask && count > 0);
  std::map<Codes, Z> groups;
  while (count--) {
    Codes v;
    for (auto &x : v)
      std::cin >> x;
    Z value;
    for (int d = 0; d < 12; ++d) {
      long x;
      std::cin >> x;
      value += Z(x) << (stride * d);
    }
    assert(std::cin);
    groups[v] += value;
  }
  return groups;
}

Z take(Z &word) {
  Z part;
  mpz_fdiv_r_2exp(part.get_mpz_t(), word.get_mpz_t(), stride);
  word >>= stride;
  return part;
}

void emit(int id, const Key &key, Totals &totals) {
  auto [k, t, l] = key;
  for (int a = 0; a <= k + t + l; a++)
    for (int b = 0; b <= k + t + l - a; b++) {
      auto &x = totals.all[a][b];
      auto &y = totals.full[a][b];
      if (x == 0) {
        assert(y == 0);
        continue;
      }
      Z all, flat;
      std::array<Z, lanes> bins;
      for (auto &v : bins) {
        Z r = take(x);
        v = take(y);
        assert(0 <= v && v <= r);
        all += r;
        flat += r - v;
      }
      assert(x == 0 && y == 0 && all % 2048 == 0);
      std::cout << id << ' ' << k << ' ' << t << ' ' << l << ' ' << a << ' '
                << b << ' ' << all / 2048 << ' ' << flat;
      for (const auto &v : bins)
        std::cout << ' ' << v;
      std::cout << '\n';
    }
}

void table(int id) {
  bool marked = id % 8 != 0;
  std::map<Key, Totals> out;
  for (int mask = 0; mask < 16; mask += 2) {
    for (const auto &[v, w] : profiles(id, mask,
                                       id < 32   ? 255
                                       : id < 40 ? 1445
                                                 : 2025)) {
      if (w == 0)
        continue;
      Poly initial{};
      initial[0][0] = __builtin_popcount(mask) % 2 ? -w : w;
      for (int k = 0; k <= maxActive - int(marked); k++) {
        Poly p = initial;
        for (int t = 0; k + t + int(marked) <= maxActive; t++) {
          const int l = int(marked), n = k + t + l;
          // Detailed rows use at most four arrivals. The scalar continuation
          // only needs the total mass for larger ordinary counts.
          if ((mask || marked) && t + l > 4)
            break;
          if (!mask || (k > 0 && t + l > 0)) {
            Poly q = p;
            if (marked)
              multiply(q, k + t, &v[6], &v[11]);
            auto &s = out[{k, t, l}];
            for (int a = 0; a <= n; a++)
              for (int b = 0; b <= n - a; b++) {
                if (!mask)
                  s.all[a][b] += q[a][b];
                if (k && n > a + b && t + l <= 4)
                  s.full[a][b] += q[a][b];
              }
          }
          if (n < maxActive)
            multiply(p, k + t, &v[3], t < 4 ? &v[9] : nullptr);
        }
        if (k < maxActive)
          multiply(initial, k, v.data());
      }
    }
  }
  for (auto &[key, s] : out)
    emit(id, key, s);
}
} // namespace

int main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < (s < 4 ? 1 : 6); r++)
      table(8 * s + r);
  std::cin >> std::ws;
  assert(std::cin.eof());
}
