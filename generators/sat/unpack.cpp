// Convert late_product/rategen.cpp's packed polynomials to census rows.
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>

using Z = mpz_class;

int main(int argc, char **argv) {
  assert(argc == 2);
  const int m = std::stoi(argv[1]);
  assert(0 <= m && m <= 5);
  const int r = m < 4 ? 255 : m == 4 ? 1445 : 2025;
  std::vector<Z> rows[29][29][2][2][3];
  int b, e, l, i, o, t;
  std::string base, word;
  while (m == 5 ? bool(std::cin >> e >> l >> i >> o >> t >> word)
                : bool(std::cin >> b >> e >> l >> i >> o >> t >> base >> word)) {
    assert(0 <= e && 0 <= l && e+l <= 28 && 0 <= i && i <= 1 &&
           0 <= o && o <= 1 && 0 <= t && t <= 2);
    Z radix = m == 5 ? Z(Z(1) << 544) : Z(base,16);
    Z value(word,16);
    auto &v = rows[e][l][i][o][t];
    assert(v.empty() && radix > 1);
    v.resize(29*(29-e-l));
    if (m == 5) {
      for (Z &z : v) {
        mpz_fdiv_r_2exp(z.get_mpz_t(),value.get_mpz_t(),544);
        value >>= 544;
      }
    } else {
      for (Z &z : v)
        mpz_fdiv_qr(value.get_mpz_t(),z.get_mpz_t(),value.get_mpz_t(),radix.get_mpz_t());
    }
    assert(value == 0);
  }
  assert(std::cin.eof());
  for (int k = 0; k <= 28; ++k)
    for (e = 0; e <= 28-k; ++e)
      for (l = 0; l <= 28-k-e; ++l)
        for (i = 0; i < 2; ++i)
          for (o = 0; o < 2; ++o)
            for (t = 0; t < 3; ++t) {
              auto &v = rows[e][l][i][o][t];
              std::cout << m << ' ' << r << ' ' << k << ' ' << e << ' ' << l
                        << ' ' << i << ' ' << o << ' ' << t;
              for (int s = 0; s <= k+e+l; ++s)
                std::cout << ' ' << (v.empty() ? Z(0) : v[29*k+s]);
              std::cout << '\n';
            }
  assert(std::cout.good());
}
