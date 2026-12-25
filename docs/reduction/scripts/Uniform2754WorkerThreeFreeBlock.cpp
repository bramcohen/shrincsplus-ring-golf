// Integer threshold comparisons for three or four ordinary free days.
// Compile and supply the word histogram with Uniform2754WorkerThreeFreeBlock.py.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Mass = unsigned long;
static_assert(sizeof(Mass) * CHAR_BIT >= 64);
#ifdef NDEBUG
#error Enable assertions for this replay
#endif

namespace {
constexpr int days = FREE_DAYS;
static_assert(days == 3 || days == 4);
#if EXTRA_OWNER
constexpr bool extra = true;
#else
constexpr bool extra = false;
#endif
#if CARRY_PAIR
constexpr bool carry = true;
#else
constexpr bool carry = false;
#endif
static_assert(!carry || !extra);
constexpr int limit = extra || carry ? 29 : 28;
constexpr int masks = 1 << days;
constexpr int events = masks * masks;
constexpr int prefix = events / 4;
constexpr int rows = events + (carry ? 3 * prefix : 0);
constexpr int shift = carry ? 2 : 0;
constexpr Mass unit = 2048;
constexpr Mass fee_scale = 1UL << 24;
constexpr Mass physical_scale = 9UL << 13;
constexpr Mass book_scale = 1UL << (11 * days);
// One normalized factor is at most 9 * 1445 * 2048^days.
// Include the fee denominator, a sign bit and room for all warm terms.
constexpr int width = 64 * ((limit * (11 * days + 14) + 24 * days + 65) / 64);

struct Atom {
    int bits;
    bool center;
    Mass mass;
};
using Row = std::vector<Atom>;
using Histogram = std::array<Mass, 4>;

void follow(Row& dst, int d, bool center, int rank, int bits, Mass w,
            bool book, bool omit_entry = false) {
    if (d == days || (!book && !center)) {
        dst.push_back({bits, center, w});
        return;
    }
    if (center) {
        assert(w % 2 == 0);
        follow(dst, d + 1, false, rank, bits | (1 << d), w / 2, book);
        follow(dst, d + 1, true, rank, bits | (rank & (1 << d)), w / 2, book);
    } else {
        assert(w % unit == 0);
        follow(dst, d + 1, false, rank, bits, w / unit * 2045, true);
        follow(dst, d + 1, false, rank, bits | (1 << d), w / unit * 2, true);
        if (!omit_entry) follow(dst, d + 1, true, rank, bits, w / unit, true);
    }
}

Mass rate(int profile, int d) {
    if constexpr (days == 3) {
        if (d < profile) return 0;
        return d == profile ? 72 : 40;
    }
    constexpr Mass table[3][5] = {{72, 40, 40, 72, 40},
                                  {0, 72, 40, 40, 72},
                                  {0, 0, 72, 40, 40}};
    return table[profile][d];
}

Row physical(int profile, int rank, int changes) {
    Row out;
    for (int d = 0; d <= days; ++d) {
        Mass w = rate(profile, d);
        if (!w) continue;
        // Bits in separate groups for direct, distance 1024, distance 1023.
        int hot = d ? 1 << (days + d - 1) : 0;
        if (d) out.push_back({1 << (2 * days + d - 1), false, w});
        if (d == days) {
            out.push_back({hot, false, w});
            continue;
        }
        bool flip = d && (changes & (1 << (d - 1)));
        out.push_back({(1 << d) | (flip ? 0 : hot), false, w});
        // With d=0 the entry branch is common and removed on both sides.
        if (d) {
            follow(out, d + 1, true, rank, flip ? hot : 0, w / 2, false);
            if (flip) out.push_back({hot, false, w / 2});
        }
    }
    Mass rest = physical_scale - rate(profile, 0) / 2;
    for (auto v : out) {
        assert(v.mass <= rest);
        rest -= v.mass;
    }
    out.push_back({0, false, rest});
    return out;
}

// A base-four digit chooses no condition or avoidance of D,H or D,C or D,H,C.
int forbidden(int index) {
    // Three extra last-day rows avoid H, C or both, leaving D unrestricted.
    if (index >= events) {
        int pattern = index / prefix - 3;
        int hot = 1 << (2 * days - 1), cold = 1 << (3 * days - 1);
        return forbidden(index % prefix) | (pattern & 1 ? hot : 0) | (pattern & 2 ? cold : 0);
    }
    int mask = 0;
    for (int d = 0; d < days; ++d) {
        int choice = (index >> (2 * d)) & 3;
        if (choice) mask |= 1 << d;
        if (choice & 1) mask |= 1 << (days + d);
        if (choice & 2) mask |= 1 << (2 * days + d);
    }
    return mask;
}

struct Linear {
    Mass center = 0, off = 0;

    void collect(const Row& row, int reject, Mass scale) {
        for (auto v : row) {
            if (!(v.bits & reject)) (v.center ? center : off) += scale * v.mass;
        }
    }

    void multiply(Integer& p, Integer& temp) const {
        temp = p * off;
        p *= center;
        p += temp << width;
    }
};

struct Type {
    std::array<Linear, rows> left;
    std::array<Linear, masks> right;

    Type(int profile, const Histogram& h, int changes) {
        for (int i = 0; i < 4; ++i) {
            if (!h[i]) continue;
            int rank = i << 2;
            auto p = physical(profile, rank, changes);
            Row u;
            follow(u, 0, false, rank, 0, book_scale, true, profile == 0);
            for (int s = 0; s < rows; ++s)
                left[s].collect(p, forbidden(s), h[i] * (book_scale >> 13));
            for (int s = 0; s < masks; ++s)
                right[s].collect(u, s, h[i] * 9);
        }
        assert(left[0].center + left[0].off == right[0].center + right[0].off);
    }
};

struct State {
    std::array<Integer, rows> p;
    std::array<Integer, masks> u;

    void append(const Type& law) {
        Integer temp;
        for (int i = 0; i < rows; ++i) law.left[i].multiply(p[i], temp);
        for (int i = 0; i < masks; ++i) law.right[i].multiply(u[i], temp);
    }
};

struct Constants {
    Integer coefficient[days + 1][days + 1];
    Integer shifted[days + 1][days + 1];
    Integer bias, mask;

    void set(int n) {
        int warm = n * (n - 1);
        int cold = 4 * warm;
        for (int m = 0; m <= days; ++m) {
            for (int s = 0; s <= m; ++s) {
                Integer k = 1;
                for (int i = 0; i < s; ++i) k *= cold - static_cast<int>(fee_scale);
                for (int i = s; i < days; ++i) k *= fee_scale;
                if (m > s) {
                    Integer term = k / fee_scale * ((m - s) * warm);
                    if constexpr (carry) shifted[m][s] = term;
                    else k += term;
                }
                coefficient[m][s] = k;
            }
        }
        mask = (Integer(1) << (width * (n + shift + 1))) - 1;
        for (int j = 0; j <= n + shift; ++j) mpz_setbit(bias.get_mpz_t(), width * (j + 1) - 1);
    }
};

struct Check {
    Constants factors[limit + 1];
    std::vector<Type> types;
    std::vector<int> counts;
    Mass cases = 0, tests = 0;

    Check() {
        for (int n = 0; n <= limit; ++n) factors[n].set(n);
    }

    void test(int n, const State& row) {
        if (extra && n != limit) return;
        ++cases;
        tests += masks * (n + 1);
        auto p = row.p;
        if constexpr (carry) {
            // Both alternate sites, whether or not a direct hit was granted.
            for (int s = 0; s < prefix; ++s)
                p[events + s] = p[s] - p[events + s] - p[5 * prefix + s] + p[6 * prefix + s];
        }
        // Replace the four entries in dimension d by two. Keep the 0 and
        // 1 positions. Remaining indices with a digit 2 or 3 are unused.
        for (int jump = prefix; jump; jump /= 4) {
            int end = events + (carry && jump < prefix ? prefix : 0);
            for (int i = 0; i < end; i += 4 * jump) {
                if (i & 0xaaaa) continue;
                for (int k = i; k < i + jump; ++k)
                    p[k + jump] = p[k] - p[k + jump] - p[k + 2 * jump] + p[k + 3 * jump];
            }
        }
        const auto& f = factors[n];
        for (unsigned m = 0; m < masks; ++m) {
            int index = 0;
            for (int d = 0; d < days; ++d)
                if (m & (1U << d)) index |= 1 << (2 * d);
            Integer delta = -(p[index] << (24 * days));
            Integer warm;
            for (unsigned s = m;; s = (s - 1) & m) {
                delta += f.coefficient[std::popcount(m)][std::popcount(s)] * row.u[s];
                if constexpr (carry) {
                    if (s != m)
                        warm += f.shifted[std::popcount(m)][std::popcount(s)] * row.u[s];
                }
                if (!s) break;
            }
            if constexpr (carry) {
                // Degree n+2-exit. Add one center for the last pair on the left,
                // two on a warm term on the right, and none on ordinary paths.
                Integer pair = p[events + index % prefix] << (24 * days);
                delta += pair;
                delta <<= 2 * width;
                delta += warm - (pair << width);
            }
            // Coefficient j counts j off at exit. Prefix sums check all
            // thresholds on the complementary number still on center.
            for (int j = 1; j <= n + shift; j *= 2) {
                delta += delta << (width * j);
                delta &= f.mask;
            }
            delta += f.bias;
            if ((delta & f.bias) != f.bias) {
                std::cerr << "Failed mask " << m << " at profile counts";
                for (auto k : counts) std::cerr << ' ' << k;
                std::cerr << '\n';
                throw std::runtime_error("Negative threshold margin");
            }
        }
    }

    void visit(size_t i, int n, const State& start) {
        State row = start;
        for (int j = 0; n + j <= limit; ++j) {
            counts[i] = j;
            if (j) row.append(types[i]);
            if (i + 1 == types.size()) test(n + j, row);
            else visit(i + 1, n + j, row);
        }
    }

    void run(int changes, const Histogram& h) {
        types.clear();
        if constexpr (days == 3) {
            for (int i = 0; i <= 3; ++i) {
                types.emplace_back(i, Histogram{1, 0, 0, 0}, changes);
                if (i < 2) types.emplace_back(i, Histogram{0, 1, 0, 0}, changes);
            }
        } else {
            for (int i = 0; i < 3; ++i) types.emplace_back(i, h, changes);
        }
        counts.resize(types.size());
        State start;
        start.p.fill(1);
        start.u.fill(1);
        visit(0, 0, start);
    }
};
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int changes = std::stoi(argv[1]);
    if (changes < 0 || changes >= (1 << (days - 1))) return 2;
    Check check;
    if constexpr (days == 3) {
        check.run(changes, {});
        assert(check.cases == (carry ? 1623160 : extra ? 278256 : 1344904));
        assert(check.tests == (carry ? 335762240 : extra ? 66781440 : 268980800));
    } else {
        Histogram h;
        int pairs = 0;
        while (std::cin >> h[0] >> h[1] >> h[2] >> h[3]) {
            assert(h[0] + h[1] + h[2] + h[3] == 1445);
            check.run(changes, h);
            ++pairs;
        }
        assert(pairs == 71 && check.cases == 71 * (carry ? 4960 : extra ? 465 : 4495));
        assert(check.tests == 71 * (carry ? 1805440 : extra ? 223200 : 1582240));
    }
    std::cout << days << " days, changes " << changes << ", histograms " << check.cases
              << ", comparisons " << check.tests << '\n';
}
