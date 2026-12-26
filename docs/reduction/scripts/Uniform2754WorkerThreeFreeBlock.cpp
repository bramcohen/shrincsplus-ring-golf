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
#include <type_traits>
#include <utility>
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
#if SUM_PAIRS
constexpr bool sum_pairs = true;
#else
constexpr bool sum_pairs = false;
#endif
#if WEIGHTED_PAIRS
static_assert(sum_pairs);
constexpr bool weighted = true;
#else
constexpr bool weighted = false;
#endif
#if INCOMING_REPEAT
static_assert(weighted && days == 4);
constexpr bool incoming = true;
#else
constexpr bool incoming = false;
#endif
#if CARRY_PAIR
static_assert(!sum_pairs);
constexpr bool carry = true;
#else
constexpr bool carry = sum_pairs;
#endif
static_assert(!carry || !extra);
constexpr int limit = extra || carry ? 29 : 28;
constexpr int masks = 1 << days;
constexpr int events = masks * masks;
constexpr int prefix = events / 4;
constexpr int shift = carry ? 2 : 0;
constexpr Mass unit = 2048;
constexpr Mass fee_scale = 1UL << 24;
constexpr Mass book_factor = sum_pairs ? 1 : 9;
constexpr Mass physical_scale = sum_pairs ? 1UL << 18 : 9UL << 13;
constexpr Mass book_scale = 1UL << (11 * days);
static_assert((book_scale * book_factor) % physical_scale == 0);
// One normalized factor is at most 9 * 1445 * 2048^days.
// With ordered pairs the extra factor is at most (1 + 29*28*17/16)^days.
// For an incoming repeat allow one more bit for a doubled first pair.
// The abstract law also has a fair departure and a 1/1024 first hit.
constexpr int bonus_bits = incoming ? days - 1 + 10 : 0;
constexpr int scale_bits = 24 * days + bonus_bits;
constexpr int payment_bits = scale_bits + (sum_pairs ? 10 * days : 0) + int(incoming);
constexpr int width = 64 * ((limit * (11 * days + 14) + payment_bits + 65) / 64);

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
    constexpr Mass peak = sum_pairs ? 256 : 72;
    constexpr Mass tail = sum_pairs ? 136 : 40;
    if constexpr (days == 3) {
        if (d < profile) return 0;
        return d == profile ? peak : tail;
    }
    constexpr Mass table[3][5] = {{peak, tail, tail, peak, tail},
                                  {0, peak, tail, tail, peak},
                                  {0, 0, peak, tail, tail}};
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

// Count outcomes once when both alternate sites are occupied.
struct Occupancy {
    static constexpr int count = events + (carry ? 3 * prefix : 0);
    using Product = std::array<Integer, count>;
    std::array<Linear, count> rule;

    void collect(const Row& p, Mass scale) {
        for (int s = 0; s < count; ++s) rule[s].collect(p, forbidden(s), scale);
    }

    const Linear& total() const { return rule[0]; }

    static void start(Product& p) { p.fill(1); }

    void append(Product& p) const {
        Integer temp;
        for (int i = 0; i < count; ++i) rule[i].multiply(p[i], temp);
    }

    struct Totals {
        Product p;
        explicit Totals(const Product& state) : p(state) {
            if constexpr (carry) {
                // Both alternate sites, whether or not a direct hit was granted.
                for (int s = 0; s < prefix; ++s)
                    p[events + s] = p[s] - p[events + s] - p[5 * prefix + s] + p[6 * prefix + s];
            }
            // Keep the 0 and 1 positions. Other digits are no longer used.
            for (int jump = prefix; jump; jump /= 4) {
                int end = events + (carry && jump < prefix ? prefix : 0);
                for (int i = 0; i < end; i += 4 * jump) {
                    if (i & 0xaaaa) continue;
                    for (int k = i; k < i + jump; ++k)
                        p[k + jump] = p[k] - p[k + jump] - p[k + 2 * jump] + p[k + 3 * jump];
                }
            }
        }

        std::pair<Integer, Integer> at(unsigned m) const {
            int index = 0;
            for (int d = 0; d < days; ++d)
                if (m & (1U << d)) index |= 1 << (2 * d);
            Integer pending;
            if constexpr (carry) pending = p[events + index % prefix];
            return {p[index] - pending, pending};
        }
    };
};

// Count every ordered assignment of alternate witnesses. A base-five digit
// means unrestricted, avoid a direct grant, select H, select C or select both.
struct Assignments {
    static constexpr int count = days == 3 ? 125 : 625;
    using Product = std::array<Integer, count>;

    struct Removal {
        int lower, letter;
    };
    struct Slot {
        int avoid = 0, size = 0;
        std::array<Removal, 2 * days> remove;
    };
    struct Term {
        int index;
        bool negate, pending;
    };

    struct Layout {
        std::array<Slot, count> slots;
        std::array<std::vector<Term>, masks> terms;

        Layout() {
            for (int i = 0; i < count; ++i) {
                Slot& slot = slots[i];
                int jump = 1;
                for (int d = 0; d < days; ++d, jump *= 5) {
                    int digit = i / jump % 5;
                    if (digit == 1) slot.avoid |= 1 << d;
                    if (digit == 2 || digit == 4) {
                        int lower = i - (digit == 2 ? 2 : 1) * jump;
                        slot.remove[slot.size++] = {lower, d};
                    }
                    if (digit == 3 || digit == 4) {
                        int lower = i - (digit == 3 ? 3 : 2) * jump;
                        slot.remove[slot.size++] = {lower, days + d};
                    }
                }
            }
            for (unsigned m = 0; m < masks; ++m) {
                for (unsigned pairs = m;; pairs = (pairs - 1) & m) {
                    unsigned direct = m ^ pairs;
                    for (unsigned s = direct;; s = (s - 1) & direct) {
                        int index = 0;
                        for (int d = days - 1; d >= 0; --d)
                            index = 5 * index + ((pairs >> d) & 1 ? 4 : (s >> d) & 1);
                        bool pending = (pairs >> (days - 1)) != 0;
                        terms[m].push_back({index, std::popcount(s) % 2 != 0, pending});
                        if (!s) break;
                    }
                    if (!pairs) break;
                }
            }
        }
    };

    static const Layout& layout() {
        static const Layout table;
        return table;
    }

    std::array<Linear, masks> any;
    std::array<std::array<Linear, 2 * days>, masks> selected;

    void collect(const Row& p, Mass scale) {
        for (int s = 0; s < masks; ++s) {
            for (const auto& v : p) {
                if (v.bits & s) continue;
                Mass weight = v.mass * scale;
                (v.center ? any[s].center : any[s].off) += weight;
                unsigned bits = v.bits >> days;
                if (bits) {
                    assert(std::has_single_bit(bits));
                    // Attach the factor once, to the C of each named pair.
                    if constexpr (weighted) {
                        if (bits >= masks) {
                            assert(weight % 16 == 0);
                            weight = weight / 16 * 17;
                            if (incoming && bits == masks) weight *= 2;
                        }
                    }
                    Linear& a = selected[s][std::countr_zero(bits)];
                    (v.center ? a.center : a.off) += weight;
                }
            }
        }
    }

    const Linear& total() const { return any[0]; }

    static void start(Product& p) {
        const auto& slots = layout().slots;
        for (int i = 0; i < count; ++i) p[i] = slots[i].size == 0 ? 1 : 0;
    }

    void append(Product& p) const {
        const auto& slots = layout().slots;
        Integer off, center;
        // The extra owner is either unselected or supplies exactly one site.
        // Lower indices still contain the product before this owner was added.
        for (int i = count - 1; i >= 0; --i) {
            const Slot& slot = slots[i];
            const Linear& base = any[slot.avoid];
            off = p[i] * base.off;
            center = p[i] * base.center;
            for (int j = 0; j < slot.size; ++j) {
                auto [lower, letter] = slot.remove[j];
                const auto& w = selected[slot.avoid][letter];
                auto src = p[lower].get_mpz_t();
                if (w.off) mpz_addmul_ui(off.get_mpz_t(), src, w.off);
                if (w.center) mpz_addmul_ui(center.get_mpz_t(), src, w.center);
            }
            p[i] = (off << width) + center;
        }
    }

    struct Totals {
        const Product& p;
        explicit Totals(const Product& state) : p(state) {}

        std::pair<Integer, Integer> at(unsigned m) const {
            Integer plain, pending;
            for (const auto& term : layout().terms[m]) {
                Integer& k = term.pending ? pending : plain;
                if (term.negate) k -= p[term.index];
                else k += p[term.index];
            }
            return {plain, pending};
        }
    };
};

using Left = std::conditional_t<sum_pairs, Assignments, Occupancy>;

// On the abstract side only. A silent owner can hit at day zero, and
// a center after day zero can hit on its first subsequent departure.
int avoid_bonus(int s) {
    if constexpr (!incoming) return 1;
    int departures = 1 << (days - 1);
    for (int d = 1; d < days; ++d)
        if (s & (1 << d)) departures -= 1 << (days - 1 - d);
    return (1024 - (s & 1)) * departures;
}

// Compare the compressed product with explicit outcomes. Give one day two
// owners at each alternate site so multiplicity differs from occupancy.
void audit() {
    if constexpr (incoming) {
        for (int s = 0; s < masks; ++s) {
            int mass = 0;
            for (int v = 0; v < masks / 2; ++v) {
                int hit = 0;
                for (int d = 1; d < days && !hit; ++d)
                    if (v & (1 << (d - 1))) hit = 1 << d;
                mass += 1023 * !(hit & s) + !((hit | 1) & s);
            }
            assert(mass == avoid_bonus(s));
        }
    }
    constexpr int n = 2 * days + 2;
    constexpr int outcomes = 1 << n;
    for (int repeated = 0; repeated < days; ++repeated) {
        Left::Product state;
        Left::start(state);
        std::vector<Row> owners;
        for (int i = 0; i < n; ++i) {
            int d = i < 2 * days ? i / 2 : repeated;
            bool hot = i % 2 == 0;
            int site = 1 << ((hot ? days : 2 * days) + d);
            int next = hot && d + 1 < days ? 1 << (d + 1) : 0;
            int hit = i >= 2 * days || (hot && d % 2 == 0) ? 1 << d : 0;
            owners.push_back({{site | next, false, 2}, {hit, !hot, 3}});
            Left owner;
            owner.collect(owners.back(), weighted ? 16 : 1);
            owner.append(state);
        }
        Left::Totals totals(state);
        Mass plain[masks][n + 1] = {}, pending[masks][n + 1] = {};
        for (int v = 0; v < outcomes; ++v) {
            int off = 0, grants = 0, hot[days] = {}, cold[days] = {};
            Mass weight = 1;
            for (int i = 0; i < n; ++i) {
                const auto& atom = owners[i][(v >> i) & 1];
                grants |= atom.bits;
                off += !atom.center;
                weight *= atom.mass;
                for (int d = 0; d < days; ++d) {
                    hot[d] += (atom.bits >> (days + d)) & 1;
                    cold[d] += (atom.bits >> (2 * days + d)) & 1;
                }
            }
            for (int m = 0; m < masks; ++m) {
                Mass ways = weight;
                for (int d = 0; d < days; ++d) {
                    int direct = (grants >> d) & 1;
                    int pairs = hot[d] * cold[d];
                    bool need = (m >> d) & 1;
                    if constexpr (weighted) {
                        // Explicit enumeration uses denominator 16 per day.
                        direct *= 16;
                        pairs *= incoming && !d ? 34 : 17;
                        if (!need) ways *= 16;
                    }
                    if (d == days - 1 && carry) {
                        if (sum_pairs && need) {
                            pending[m][off] += ways * pairs;
                            ways *= direct;
                        } else if (!sum_pairs && pairs) {
                            pending[m][off] += ways;
                            ways = 0;
                        } else if (need) {
                            ways *= direct;
                        }
                    } else if (need) {
                        ways *= sum_pairs ? direct + pairs : int(direct || pairs);
                    }
                }
                plain[m][off] += ways;
            }
        }
        for (int m = 0; m < masks; ++m) {
            auto [ordinary, marked] = totals.at(m);
            Integer p, q;
            for (int i = n; i >= 0; --i) {
                p = (p << width) + plain[m][i];
                q = (q << width) + pending[m][i];
            }
            if constexpr (weighted) {
                // In the product the denominator is 16 per owner.
                p <<= 4 * (n - days);
                q <<= 4 * (n - days);
            }
            assert(ordinary == p && marked == q);
        }
    }
    std::cout << days << " days, explicit outcome and mask checks " << days * outcomes * masks << '\n';
}

struct Type {
    Left left;
    std::array<Linear, masks> right;

    Type(int profile, const Histogram& h, int changes) {
        for (int i = 0; i < 4; ++i) {
            if (!h[i]) continue;
            int rank = i << 2;
            auto p = physical(profile, rank, changes);
            Row u;
            follow(u, 0, false, rank, 0, book_scale, true, profile == 0);
            left.collect(p, h[i] * (book_scale * book_factor / physical_scale));
            for (int s = 0; s < masks; ++s)
                right[s].collect(u, s, h[i] * book_factor);
        }
        const auto& mass = left.total();
        assert(mass.center + mass.off == right[0].center + right[0].off);
    }
};

struct State {
    Left::Product p;
    std::array<Integer, masks> u;

    void append(const Type& law) {
        Integer temp;
        law.left.append(p);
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
        const Left::Totals left(row.p);
        const auto& f = factors[n];
        for (unsigned m = 0; m < masks; ++m) {
            auto [plain, pending] = left.at(m);
            Integer delta = -(plain << scale_bits);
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
                Integer pair = pending << scale_bits;
                delta <<= 2 * width;
                delta += warm - (pair << width);
            }
            // Degree n+shift minus the paid exit count. Prefix sums
            // check all thresholds on that count.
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
        Left::start(start.p);
        for (int s = 0; s < masks; ++s) start.u[s] = avoid_bonus(s);
        visit(0, 0, start);
    }
};
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    if (std::string(argv[1]) == "audit") {
        audit();
        return 0;
    }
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
