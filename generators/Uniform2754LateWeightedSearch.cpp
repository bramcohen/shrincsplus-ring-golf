// Search for K=5 plans. Run through Uniform2754LateWeightedInputs.py.
// The output is a candidate for kernel verification in LateWeightedShare.
// Every date emits the reserve step, the tail ratio and the packed-cell inputs.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
using namespace std;
double bin[78][78], runPrice[44][4][4];
constexpr int K = 5;
double point(int u, int t, int distance, bool virgin) {
  long long D = 1LL << t;
  // Initial off-owner segment misses the central copy.
  double init = (u * D <= distance ? 0.
                                   : double((u * D + 2048) / 2049 - D / 2049) /
                                         ((u - 1) * D));
  double released = distance == 2049   ? 1. / 2048
                    : distance == 1024 ? 1. / 1024
                                       : 1. / 512;
  return max(init, !virgin && t >= 9 ? released : 0.);
}

double H, Z, U, C;
struct Val {
  double val[79][2][4][2] = {};
  double &at(int k, int p, int r, int f) { return val[k][p][r][f]; }
};
struct Quad {
  double a = 0, b = 0, c = 0;
  void add(double v, double x = 1, double y = 0, double z = 1, double w = 0) {
    a += v * x * z;
    b += v * (y * z + w * x);
    c += v * y * w;
  }
  double eval(double x) const { return a + x * (b + x * c); }
};
Quad coef[78][2][4][2];
void run(int u, int n, int j) {
  int b = j / 4 * 4, start = b - (j % 4 < 2 ? 12 : 8);
  Val D, E;
  double lambda = 1; // Charge per previously retained inactive lane.
  double R = 1;
  for (int t = j; t >= 0; --t) {
    bool post = t >= start;
    double infl = (t % 4 == 3 || t == j) ? (t < 4   ? 1.003
                                            : t < 8 ? 1.011
                                                    : 1.005)
                                         : 1;
    int age = t - (post ? start : 0);
    double flag = t >= b - 4   ? H
                  : t >= b - 8 ? H + (j != b)
                               : (j == b ? Z + 1 : 1);
    int F = post && t % 4 ? 1 : 0;
    auto maxrun = [&](int k, int p) {
      return !p && k >= 1 && k <= 3 ? t % 4 : 0;
    };
    // Point budgets are affine in the inactive count.
    double rate[4][2] = {};
    for (int l = 0; l < 4; l++) {
      int d = t + (l >= 2), dist = l == 0 ? 2049 : l == 3 ? 1023 : 1024;
      double init = ldexp(ceil(ldexp(point(u, d, dist, true), 48)), -48);
      double ret = age >= (l >= 2 ? 8 : 9)
                       ? ldexp(ceil(ldexp(point(u, d, dist, false), 48)), -48)
                       : 0;
      if (post) {
        double r = ldexp(ceil(ldexp(point(u, d, dist, false), 48)), -48);
        rate[l][0] = max(U * init, ret);
        rate[l][1] = U * r - rate[l][0];
      } else {
        rate[l][0] = init;
        rate[l][1] = ret / lambda - init;
      }
    }
    // Ratios of shifted binomial averages control all k above K.
    double nextR = R;
    double phi = post ? 1 : lambda;
    double rr = nextR;
    for (int pp = 0; pp < 2; pp++)
      for (int ff = 0; ff < 2; ff++) {
        auto V = [&](int i) { return D.at(i, pp, 0, ff); };
        if (!(V(1) > 0))
          continue;
        double last = 0;
        for (int c = 0; c <= K; c++) {
          double sum = 0;
          for (int i = 0; i <= K; ++i)
            sum += bin[K][i] * pow(phi, K - i) * V(min(K, i + c)) *
                   pow(nextR, max(0, i + c - K));
          if (last > 0)
            rr = max(rr, sum / last);
          last = sum;
        }
      }
    R = ceil(max(1., (phi + rr) / 2) * 65536 + 1) / 65536;
    double step = 1;
    for (int k = 0; k <= K; k++)
      for (int p = 0; p <= 1 && k + 2 * p <= n; p++)
        for (int run = 0; run <= maxrun(k, p); run++)
          for (int f = 0; f <= F; f++) {
            Quad &q = coef[k][p][run][f];
            q = {};
            int y = n - k - 2 * p;
            bool rebate = t >= j - 8 && !f;
            for (int i = (t == j ? k : 0); i <= k; ++i)
              for (int mode = 0; mode <= (p ? 2 : 0); mode++) {
                int s = i + (mode == 2);
                bool serve = p && mode == 0;
                double w = ldexp(bin[k][i], -k);
                if (p)
                  w *= serve ? (rebate ? .75 : 3) : (rebate ? .25 : .75);
                if (!post)
                  w *= pow(lambda, k + 2 * p - s);
                auto go = [&](int k1, int p1, bool extra, bool fresh,
                              int test) {
                  bool set = post && (extra || (t >= b && (k || fresh)));
                  double base = w * (set && !f ? flag : 1);
                  int r = 0;
                  if (t == j)
                    return base;
                  if (test > 0 && test <= 3) {
                    base *= runPrice[t][test][run];
                    if (k1 == test)
                      r = run + 1;
                  } else if (test < 0) {
                    base *= runPrice[t][1][0];
                    if (test == -2 && k1 == 1 && k < K)
                      r = 1;
                  }
                  bool close = t % 4 == 3;
                  return base *
                         D.at(k1, p1, close ? 0 : r, close ? 0 : (f || set));
                };
                if (t == j || serve || k)
                  q.add(go(s, 0, p, false, !serve && i == k ? k : 0));
                if (t == j || !y)
                  continue;
                double v = go(s, 0, p, true, 0) * .5 * (post ? 1 : lambda);
                double v1 = go(s, 0, true, true, -1) * (rebate && !p ? .5 : 1) *
                            (post ? 1 : lambda);
                double v2 = go(s + 1, 0, p, true, -2) * .5;
                q.add(v + v1, rate[1][0] * y, rate[1][1]);
                q.add(v + v2, rate[0][0] * y, rate[0][1]);
                if (i == k && y >= 2)
                  q.add(go(s, 1, p, true, 0), rate[2][0] * y, rate[2][1],
                        rate[3][0] * y, rate[3][1]);
              }
            if (y > 0 && q.a > 0 && !k)
              step = max(step, q.eval(1) / q.a);
          }
    for (int k = 0; k <= K; k++)
      for (int p = 0; p <= 1 && k + 2 * p <= n; p++)
        for (int run = 0; run <= maxrun(k, p); run++)
          for (int f = 0; f <= F; f++) {
            Quad &q = coef[k][p][run][f];
            step = ceil(step * 65536) / 65536;
            // Retain just the constant, linear, and quadratic binomial terms.
            double v = q.a, L = 1;
            for (int i = 1; i <= n - k - 2 * p; i++) {
              L = 1 + i * (step - 1) +
                  i * (i - 1) / 2 * (step - 1) * (step - 1);
              v = max(v, q.eval(i) / L);
            }
            E.at(k, p, run, f) =
                ldexp(ceil(ldexp(v * infl * 1.00001, 160)), -160);
          }
    cout << "T " << t << " " << fixed << setprecision(0)
         << (step - 1) * 65536 << " " << R * 65536;
    for (int k = 0; k <= K; ++k)
      for (int p = 0; p <= 1; ++p)
        for (int run = 0; run <= maxrun(k, p); ++run)
          for (int f = 0; f <= F; ++f) {
            const Quad &q = coef[k][p][run][f];
            double v = E.at(k, p, run, f), e = step - 1;
            double slope = v * (e - e * e / 2) - infl * q.b;
            double curve = v * e * e / 2 - infl * q.c;
            int i = 0;
            while (i < n - k - 2 * p && slope + (2*i+1)*curve < 0)
              ++i;
            int slot = f*21 + (run ? 12+(k-1)*3+(run-1) : k*2+p);
            cout << " " << slot << " " << ldexp(v,160) << " " << i;
          }
    cout << defaultfloat << setprecision(17) << '\n';
    lambda *= step;
    if (t == start) {
      for (int k = 0; k <= K; k++)
        for (int p = 0; p <= 1 && k + 2 * p <= n; p++)
          E.at(k, p, 0, 0) *= pow(U, k + 2 * p);
      R *= U;
    }
    D = E;
    E = {};
    for (int k = K + 1; k <= n; k++)
      for (int p = 0; p <= 1; p++)
        for (int f = 0; f <= F; f++)
          D.at(k, p, 0, f) = D.at(k - 1, p, 0, f) * R;
  }
  double ans = 0;
  for (int k = 0; k <= n; k++)
    ans +=
        D.at(k, 0, 0, 0) * bin[n][k] * pow(1. / u, k) * pow(1 - 1. / u, n - k);
  cout << j << " " << __builtin_ctz(u) - 4 << " " << n << " "
       << ans * C / 1048576 << endl;
}
int main() {
  cout << setprecision(17);
  for (int bank = 0; bank < 4; bank++)
    for (int k = 1; k <= 3; k++)
      for (int r = 0; r < 4; r++) {
        int price;
        if (!(cin >> price)) return 2;
        for (int t = 0; t < 44; t++)
          if (min(t / 4, 2) + (t >= 32) == bank)
            runPrice[t][k][r] = price / 65536.;
      }
  for (int i = 0; i <= 77; i++) {
    bin[i][0] = 1;
    for (int h = 1; h <= i; h++)
      bin[i][h] = bin[i - 1][h - 1] + bin[i - 1][h];
  }
  int u, n, j;
  while (cin >> u >> n >> j >> U >> H >> Z >> C) {
    if (n < 9 || n > 28 || j < 32 || j > 39 || (u != 16 && u != 32 && u != 64))
      return 2;
    run(u, n, j);
  }
}
