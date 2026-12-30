// Exact, checked nonnegative arithmetic for the prefix replay. The only
// products needed are by at most two words. Overflow aborts the replay.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

namespace prefix {
struct Weight {
  using Digit = std::uint64_t;
  using Pair = __uint128_t;
  static constexpr int N = 8;
  std::array<Digit, N> a{};

  Weight(Digit value = 0) { a[0] = value; }
  explicit operator bool() const {
    Digit bits = 0;
    for (auto x : a)
      bits |= x;
    return bits != 0;
  }
  bool operator<(const Weight &b) const {
    for (int i = N - 1; i >= 0; --i)
      if (a[i] != b.a[i])
        return a[i] < b.a[i];
    return false;
  }
  Weight &operator+=(const Weight &b) {
    Pair carry = 0;
    for (int i = 0; i < N; ++i) {
      carry += Pair(a[i]) + b.a[i];
      a[i] = Digit(carry);
      carry >>= 64;
    }
    assert(!carry);
    return *this;
  }
  Weight operator-(const Weight &b) const {
    Weight v;
    Pair borrow = 0;
    for (int i = 0; i < N; ++i) {
      Pair x = Pair(a[i]) - b.a[i] - borrow;
      borrow = x >> 127;
      v.a[i] = Digit(x);
    }
    assert(!borrow);
    return v;
  }
  Weight operator*(Pair b) const {
    Weight v;
    for (int j = 0; b; ++j, b >>= 64) {
      Pair carry = 0;
      for (int i = 0; i < N; ++i) {
        carry += Pair(a[i]) * Digit(b);
        if (i + j < N) {
          carry += v.a[i + j];
          v.a[i + j] = Digit(carry);
        } else
          assert(!carry);
        carry >>= 64;
      }
      assert(!carry);
    }
    return v;
  }
  Weight &operator*=(Digit b) { return *this = *this * b; }

  Weight operator<<(int shift) const {
    assert(0 <= shift && shift < 64 * N);
    Weight v;
    int q = shift / 64, r = shift % 64;
    for (int i = 0; i < N; ++i) {
      Pair u = Pair(a[i]) << r;
      if (i + q < N)
        v.a[i + q] |= Digit(u);
      else
        assert(!u);
      if (i + q + 1 < N)
        v.a[i + q + 1] |= Digit(u >> 64);
      else
        assert(!(u >> 64));
    }
    return v;
  }

  Weight ceilShift(int shift) const {
    assert(0 <= shift && shift < 64 * N);
    Weight v;
    int q = shift / 64, r = shift % 64;
    Digit discarded = a[q] & ((Digit(1) << r) - 1);
    for (int i = 0; i < q; ++i)
      discarded |= a[i];
    for (int i = q; i < N; ++i) {
      v.a[i - q] = a[i] >> r;
      if (r && i + 1 < N)
        v.a[i - q] |= a[i + 1] << (64 - r);
    }
    if (discarded)
      v += 1;
    return v;
  }

  friend std::ostream &operator<<(std::ostream &os, Weight v) {
    if (!v)
      return os << '0';
    std::string s;
    while (v) {
      Pair rem = 0;
      for (int i = N - 1; i >= 0; --i) {
        rem = (rem << 64) | v.a[i];
        v.a[i] = Digit(rem / 10);
        rem %= 10;
      }
      s.push_back(char('0' + rem));
    }
    std::reverse(s.begin(), s.end());
    return os << s;
  }
  friend std::istream &operator>>(std::istream &is, Weight &v) {
    std::string s;
    is >> s;
    v = 0;
    for (char c : s) {
      assert('0' <= c && c <= '9');
      v *= 10;
      v += c - '0';
    }
    return is;
  }
};

// Given 0 <= num <= den, compute ceil(num * 2^48 / den) by binary division.
inline std::uint64_t scaledQuote(Weight num, const Weight &den) {
  assert(den && !(den < num));
  if (!(num < den))
    return std::uint64_t(1) << 48;
  std::uint64_t q = 0;
  for (int i = 0; i < 48; ++i) {
    q <<= 1;
    num += num;
    if (!(num < den)) {
      num = num - den;
      ++q;
    }
  }
  return q + bool(num);
}
} // namespace prefix
