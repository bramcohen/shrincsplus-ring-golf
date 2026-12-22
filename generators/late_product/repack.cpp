// Re-encode the 29-by-29 coefficient grid in base 2^544.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && std::string(argv[1]) != "--second-only"))
        return 2;
    int b, e, l, i, o, t;
    std::string h, H;
    while (std::cin >> b >> e >> l >> i >> o >> t >> h >> H) {
        if (b != 1 && argc == 2) continue;
        mpz_class r(h, 16), z(H, 16), stride;
        assert(r > 0 && r < (mpz_class(1) << 544));
        mpz_pow_ui(stride.get_mpz_t(), r.get_mpz_t(), 29);
        // Append least significant digits first, then trim and reverse once.
        std::string word;
        for (int k = 0; k <= 28-e-l; ++k) {
            mpz_class row;
            mpz_tdiv_qr(z.get_mpz_t(), row.get_mpz_t(), z.get_mpz_t(), stride.get_mpz_t());
            for (int s = 0; s < 29; ++s) {
                mpz_class v;
                mpz_tdiv_qr(row.get_mpz_t(), v.get_mpz_t(), row.get_mpz_t(), r.get_mpz_t());
                assert(s <= k+e+l || v == 0);
                std::string part = v.get_str(16);
                word.append(part.rbegin(), part.rend());
                word.append(136-part.size(), '0');
            }
            assert(row == 0);
        }
        assert(z == 0);
        while (!word.empty() && word.back() == '0') word.pop_back();
        assert(!word.empty());
        std::reverse(word.begin(), word.end());
        std::cout << b << " " << e << " " << l << " " << i << " " << o << " " << t
                  << " 1" << std::string(136, '0') << " " << word << "\n";
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
