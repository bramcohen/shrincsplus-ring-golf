#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>

#include <iostream>
#include <vector>
using namespace std;
constexpr int N = 2049;
using Real = uint64_t;
using Wide = __uint128_t;
constexpr Real G = 1000000000000ULL;
Real up(Wide n, Wide d) {
  Wide r = (n + d - 1) / d;
  assert(r < 1000000 * G);
  return Real(r);
}
bool compress = true;
struct Mat {
  Real a[9] = {};

  void push(Real v, Real fac) {
    assert(v < 20 * G && fac >= G && fac <= 216 * G);
    for (int i = 0; i < 9; i += 3) {
      Real x = a[i], y = a[i + 1], z = a[i + 2];
      a[i] = up(Wide(x + z) * G, fac);
      a[i + 1] = up(Wide(x) * 8628 * v, Wide(100000) * fac);
      a[i + 2] = up(Wide(y + z) * v, fac);
    }
  }
  bool dom(const Mat &m) const {
    for (int i = 0; i < 9; i++)
      if (a[i] < m.a[i])
        return false;
    return true;
  }
  Real trace() const { return a[0] + a[4] + a[8]; }
};
using Bank = array<vector<Mat>, 16>;
bool add(vector<Mat> &bank, const Mat &m) {
  if (compress)
    for (auto &a : bank) {
      bool smaller = true, bigger = true;
      for (int i = 0; i < 9; i++) {
        if (m.a[i] > a.a[i] + a.a[i] / 5 + 1000000000)
          smaller = false;
        if (a.a[i] > m.a[i] + m.a[i] / 5 + 1000000000)
          bigger = false;
      }
      if (smaller || bigger) {
        for (int i = 0; i < 9; i++)
          a.a[i] = max(a.a[i], m.a[i]);
        return true;
      }
    }
  for (auto &a : bank)
    if (a.dom(m))
      return false;
  for (int i = int(bank.size()) - 1; i >= 0; i--)
    if (m.dom(bank[i])) {
      bank[i] = bank.back();
      bank.pop_back();
    }
  bank.push_back(m);
  return true;
}

void output(int n, const Bank &bank, bool fast = false) {
  for (int b = 0; b < 16; b++)
    for (auto &z : bank[b]) {
      cout << n << " " << b << " " << fast;
      for (auto e : z.a)
        cout << " " << e;
      cout << "\n";
    }
}
int main() {
  int bit, prev, root;
  Real s, k, base[N];
  while (cin >> bit >> prev >> root >> s >> k) {
    for (auto &x : base) {
      cin >> x;
      assert(cin && x < 12 * G);
    }
    assert(k >= G && k <= 6 * G && s >= G && s <= 6 * G);
    int cut = (root + 1023) % N;

    for (int start = 0; start < 4; start++) {
      Bank cur, nxt;
      for (int j = 0; j < 16; j++) {
        Mat z;
        z.a[0] = z.a[4] = z.a[8] = G;
        int b = start;
        for (int i = 0; i < 4; i++) {
          int w = (j >> i) & 1;
          z.push(base[(cut + i) % N] + (w || (b >> 1) ? k : 0),
                 w ? s * ((b >> 1) ? 1 : 6) : G);

          b = (b % 2) * 2 + w;
        }
        // subtract the all-empty 4-step transfer (only E and more may enter).
        Real weight = G;
        int m = start;
        for (int i = 0; i < 4; i++) {
          int w = (j >> i) & 1;
          assert(((1025 * ((cut + i) % N) + 1 - bit - prev - 1023 + 2 * N) %
                  N) >= 4);
          if (w)
            weight = Wide(weight) * G / (s * ((m >> 1) ? 1 : 6));
          m = (m % 2) * 2 + w;
        }
        for (auto &x : z.a)
          x *= 6;
        z.a[0] -= 5 * weight;
        z.a[6] -= 5 * weight;
        add(cur[b + (j ? 4 : 0)], z);
      }

      cout << "start " << start << "\n";
      for (int i = 4; i < N; i++) {

        if (i == 10 || i == 1060) {
          int end = i == 10 ? 990 : 2040;
          Real v = 0;
          for (int j = i; j < end; j++)
            v = max<Real>(50000000, max(v, base[(cut + j) % N]));

          for (auto &b : cur)
            for (auto &z : b)
              for (auto &e : z.a)
                e = max<Real>(e, 10000000);
          // Upper ray for continuation after two selected bits. All proposed
          // inequalities, including those from this heuristic, are checked in
          // Lean.
          Real Z = (s * 998 / 1000 - G) / 1000000 - 10;
          Real Y = 84690;
          compress = false;
          Bank dec;
          for (int b : {4, 5, 6, 7, 12, 13, 14, 15})
            dec[b].swap(cur[b]);
          for (int j = 0; j < 50; j++) {
            Bank nd = dec;
            bool change = false;
            for (int b : {4, 5, 6, 7, 12, 13, 14, 15})
              for (auto &z : dec[b])
                for (int w = 0; w <= 1; w++) {
                  Mat m = z;
                  m.push(v + (w || (b & 2) ? k : 0),
                         w ? s * ((b & 2) ? 1 : 6) : G);
                  for (auto &e : m.a)
                    e = up(Wide(e) * 1000, 998);
                  int dest = (b & 1) * 2 + w + (b & 12);
                  if (dest % 4 == 0 && b % 4 == 0) {
                    add(cur[dest], m);
                    continue;
                  }
                  if (dest % 4 == 3) {
                    for (int i = 0; i < 9; i += 3) {
                      Real X = max<Real>(
                          {m.a[i], up(Wide(m.a[i + 1]) * 1000000, Y),
                           up(Wide(m.a[i + 2]) * 1000000, Z), 100000000});
                      m.a[i] = X;
                      m.a[i + 1] = up(Wide(X) * Y, 1000000);
                      m.a[i + 2] = up(Wide(X) * Z, 1000000);
                    }
                  }
                  change |= add(nd[dest], m);
                }
            swap(nd, dec);
            if (!change)
              break;
            if (j == 49) {
              cerr << "dec fail" << endl;
              return 1;
            }
          }
          // Persistent envelope, permitting growth of 50001/50000 per site.
          int it = 0, ct = 0;
          for (; it < 1000; it++) {
            bool any = false;
            nxt = cur;
            for (int b = 0; b < 16; b++)
              for (auto &z : cur[b])
                for (int w = 0; w < 2; w++) {
                  Mat y = z;
                  y.push(v + (w || (b & 2) ? k : 0),
                         w ? s * ((b & 2) ? 1 : 6) : G);
                  for (auto &a : y.a)
                    a = up(Wide(a) * 50000, 50001);
                  int j = (b & 1) * 2 + w + ((b & 12) | (w ? 4 : 0));
                  any |= add(nxt[j], y);
                }
            swap(nxt, cur);
            ct = 0;
            for (auto &b : cur)
              ct += b.size();
            if (!any)
              break;
            if (ct > 3000)
              break;
          }
          output(i, cur);
          output(i, dec, true);
          if (it >= 1000 || ct > 3000)
            return 2;
          for (auto &b : cur)
            for (auto &z : b)
              for (auto &e : z.a)
                e = up(Wide(e) * 102, 100);
          for (int b : {4, 5, 6, 7, 12, 13, 14, 15})
            for (auto z : dec[b]) {
              for (auto &e : z.a)
                e = up(Wide(e) * 15, 100);
              add(cur[b], z);
            }

          compress = true;
          i = end - 1;
          continue;
        }

        output(i, cur);
        int x = (cut + i) % N;
        int par = (1025 * x + 1 - bit + N) % N;
        bool hit = ((par - prev - 1023 + 2 * N) % N) < 4;
        for (auto &v : nxt)
          v.clear();
        for (int b = 0; b < 16; b++)
          for (const auto &z : cur[b])
            for (int w = 0; w <= 1; w++) {
              int h = hit && w && b < 8;
              Mat y = z;
              y.push(base[x] + (w || (b & 2) ? k : 0),
                     w ? s * ((b & 2) ? 1 : 6) * (h ? 6 : 1) : G);

              add(nxt[(b & 1) * 2 + w + ((b & 12) | (w ? 4 : 0) | (h ? 8 : 0))],
                  y);
            }
        swap(nxt, cur);
      }
      output(N, cur);
      for (int b : {4, 12})
        for (auto &z : cur[b + start])
          assert(z.trace() <= G);
    }
  }
}
