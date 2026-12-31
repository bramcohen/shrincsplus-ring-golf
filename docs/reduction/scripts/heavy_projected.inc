// Alternate suffix after Activation in Uniform2754WorkerThreePrefixFold.cpp.
// Built by heavy_projected.py for the nine groups in HeavyProjectedLoads2752.
using Fees = std::array<Weight, 4>;
using Pool = std::unordered_map<Word, Fees>;
struct Atom {
  int t, i, j;
  Word p;
};
struct Summary {
  Word skip[4], extra[4];
  std::vector<Atom> old;
};
struct Packet {
  Weight skip[4], extra[4], old[4][4][4];
};
using Packets = std::unordered_map<Word, Packet>;
std::unordered_map<Word, Summary> tables[8];
void append(Packets &ps, Word id, const Weight &mass, Bank &bank, int b,
            bool last) {
  const int k = (id >> 16) & 255;
  auto &pool = ps[id & 0xffffff];
  auto [it, fresh] = tables[2 * b + last].try_emplace(id >> 16);
  auto &tab = it->second;
  if (fresh) {
    Marks old = Marks::unpack(id >> 24);
    int mark = length(old.active), anon = k - mark;
    auto update = [](Marks m, int k, int bit, Test t) {
      if (t == Test::Leave)
        m.retired = insert(m.retired, bit);
      if (t == Test::Join)
        m.active = insert(m.active, bit);
      if (t == Test::Old && k <= 3) {
        Word v = 0;
        for (int a = 0; a < k; a++) {
          v = insert(v, bit | (m.active & 15));
          m.active >>= 4;
        }
        m.active = v;
      }
      return m;
    };
    auto quote = [&](Marks m) {
      return bank.quote(merge(m.active, m.retired), last ? 8 : 0);
    };
    for (auto c : {Test::Skip, Test::Old, Test::Join, Test::Leave}) {
      auto m = update(old, k, 4, c);
      tab.skip[int(c)] = quote(m);
      tab.extra[int(c)] = last ? 0 : quote(update(m, 0, 8, Test::Join));
      for (int i = 0; i <= std::min(k, 3); i++) {
        if (c == Test::Old && i != k)
          continue;
        int start = i + (c == Test::Join);
        for (int j = start; j <= std::min(start + 1, 3); ++j) {
          Wide v = 0;
          for (int keep = 0; keep < (1 << mark); keep++) {
            Marks s = old.retain(keep);
            int a = i - length(s.active);
            if (a < 0 || a > anon)
              continue;
            v += choose[anon][a] *
                 quote(update(update(s, k, 4, c), j, 8, Test::Old));
          }
          assert(v <= UINT64_MAX);
          if (v)
            tab.old.push_back({int(c), i, j, Word(v)});
        }
      }
    }
  }
  for (int c = 0; c < 4; c++) {
    pool.skip[c] += mass * tab.skip[c];
    pool.extra[c] += mass * tab.extra[c];
  }
  for (auto a : tab.old)
    pool.old[a.t][a.i][a.j] += mass * a.p;
}

long long calls = 0, runs = 0, sources = 0, splits = 0, coords = 0;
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

  void advance(Word id, const Weight &mass, Layer &next, Profiles &out,
               Pool &pool, const Fees *fees = nullptr,
               const Packet *packets = nullptr) const {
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
              int q = 0;
              while (q < size &&
                     !(actions[q].pair && actions[q].added == a + c))
                ++q;
              if (q < size)
                actions[q].rate += mult;
              else
                actions[size++] = {Test::Skip, a + c, 96, mult, true};
            }
          }
      }

    // Raise the group only after constructing the original slot rates.
    if (t == row.start) {
      const int level = row.n <= 31   ? 124
                        : row.n <= 36 ? 88
                        : row.n == 37 ? 40
                                      : 96;
      while (g < 7 && !(level & (1 << g)))
        ++g;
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
    if (close && !fees) {
      for (auto check : {Test::Skip, Test::Old, Test::Join}) {
        if (last && check == Test::Join)
          continue;
        Marks m = change(old, check);
        price[int(check)] =
            bank.quote(merge(m.active, m.retired), last ? bit : 0);
      }
      price[int(Test::Leave)] = price[int(Test::Join)];
      auto &acc = pool[id & 0xffffff];
      for (int a = 0; a < 4; ++a)
        acc[a] += mass * price[a];
      return;
    }

    const int subsets = 1 << marked, anon = k - marked;
    sources++;
    splits += last ? 1 : subsets;
    coords += last ? 1 : subsets * (anon + 1);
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
            if (row.j % 4 == 1 && t == row.block - 8)
              flags &= ~1;
            calls++;
            // contiguous anonymous survivor run for this move
            if (last || pair ||
                (packets && center + (test == Test::Join) <= 3) || a == 0 ||
                (packets && center + (test == Test::Join) == 4) ||
                (!fresh && !serves && i == k))
              runs++;
            if (packets) {
              int s = center + (test == Test::Join), c = int(test);
              assert(s >= i && s <= i + 2 && i <= k);
              auto &v = pool[pack(s, r + add, pair, flags, g)];
              auto pay = [&](Weight a) {
                return rounded(a * factor * rate, k + 2 + power);
              };
              auto skip = packets->skip[c] * choose[k][i];
              auto join = pay(packets->extra[c] * choose[k][i]);
              auto base = pay(skip);
              v[int(Test::Skip)] += base;
              v[int(Test::Join)] += join;
              v[int(Test::Leave)] += join;
              v[int(Test::Old)] += s > 3 ? base : pay(packets->old[c][i][s]);
              return;
            }
            Weight value =
                fees ? (*fees)[int(test)] * choose[anon][a] * factor * rate
                     : base * rate;
            if (close)
              assert(fees);
            value = rounded(value, k + 2 + power + (close ? 48 : 0));
            if (!value)
              return;
            int s = center + (test == Test::Join);
            if (last)
              finish(out, r + add, s, flags, value);
            else if (t % 4 == 2) {
              Date closeDate(row, t + 1);
              closeDate.advance(
                  pack(s, r + add, pair, flags, g, dest[int(test)]), value,
                  next, out, pool);
            } else
              next[pack(s, r + add, pair, flags, g, dest[int(test)])] += value;
          };
          if (last || serves || k) {
            bool test = last || (!serves && k == i);
            emit(test ? Test::Old : Test::Skip, 0, false, false, 1, 0);
          }
          // Pending activations agree in modes zero and one. Idle differs.
          if (p && mode == 1)
            continue;
          if (serves) {
            factor += rebate ? 1 : 3;
            base = chunk * factor;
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
  const Weight threshold = Weight(1) << (cut);
  static Layer first, second, even;
  static std::vector<Weight> a, b, c;
  static int width, count, thresholdBit, previous;
  if (row.j == 36) {
    width = row.u;
    count = row.n;
    thresholdBit = cut;
  } else
    require(row.u == width && row.n == count && thresholdBit == cut &&
            row.j == previous + 1);
  previous = row.j;
  std::vector<Weight> drops;
  if (row.j % 2) {
    current = even;
    drops = c;
  } else if (row.j == 38) {
    current = first;
    drops = a;
  } else if (row.j > 38) {
    current = second;
    drops = b;
  }
  for (auto &d : drops)
    std::cout << d << ' ';
  for (int t = int(drops.size()); t <= row.j; t++) {
    if (t == 24 && row.j == 36) {
      first = current;
      a = drops;
    }
    if (t == 28 && row.j == 38) {
      second = current;
      b = drops;
    }
    if (t == row.j - 8 && row.j % 2 == 0) {
      even = current;
      c = drops;
    }
    Date date(row, t);
    Pool pool;
    calls = 0;
    runs = sources = splits = coords = 0;
    long long live = 0;
    next.clear();
    Packets packets;
    Weight drop = 0;
    const Weight limit = Weight(1) << (257 + t);
    for (const auto &[id, w] : current) {
      require(w < limit);
      if (w < threshold)
        drop += w * ((id & 4096) ? 5 : 1);
      else if (t % 4 == 2 && t < row.j) {
        ++live;
        append(packets, id, w, date.bank,
               t < 4    ? 0
               : t < 8  ? 1
               : t < 32 ? 2
                        : 3,
               t + 1 == row.j);
      } else
        ++live, date.advance(id, w, next, out, pool);
    }
    if (t % 4 == 2 && t < row.j) {
      for (auto &[id, v] : packets)
        date.advance(id, Weight(0), next, out, pool, nullptr, &v);
      std::cerr << row.n << " " << t << " " << live << " " << packets.size()
                << " " << calls << " " << runs << " " << sources << " "
                << splits << " " << coords << " " << 0 << std::endl;
      std::cout << drop << ' ';
      drops.push_back(drop);
      t++;
      Date closeDate(row, t);
      calls = 0;
      runs = sources = splits = coords = 0;
      live = pool.size();
      drop = 0;
      for (auto &[id, fees] : pool)
        closeDate.advance(id, Weight(0), next, out, pool, &fees);
    } else
      for (auto &[id, fees] : pool)
        date.advance(id, Weight(0), next, out, pool, &fees);
    std::cerr << row.n << " " << t << " " << live << " " << pool.size() << " "
              << calls << " " << runs << " " << sources << " " << splits << " "
              << coords << " " << next.size() << std::endl;
    require(drop < limit);
    std::cout << drop << ' ';
    drops.push_back(drop);
    current.swap(next);
  }
  profiles(out);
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
    require(kind == 'r' && j >= 36 && j <= 43 && n <= 45);
    run(Task(u, n, j, true), parameter);
    std::cout << std::endl;
  }
  return std::cin.eof() ? 0 : 1;
}
