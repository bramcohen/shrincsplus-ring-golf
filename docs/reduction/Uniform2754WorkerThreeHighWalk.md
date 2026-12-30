# Terminal prices in both high regions

> **Walk update.** The two degree regions and the menu calculation are
> unchanged. The corrected Walk ceilings for loads 13–19 sum to
> 32.736001004 µG.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper result, unrefereed.** Use the [midpoint source](https://github.com/bramcohen/shrincsplus-ring-golf/tree/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src)
and the book, menu, terminal and weight identifications of
[Walk](Uniform2754WorkerThreeWalk.md) §1. The table bounds
[joined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) 79–85 at index q−1. Prices are billionths of
a µG. Each width column sums eight separate upward roundings.

| q | Width 16 | Width 32 | Width 64 | Upper sum | fiveReference |
|---:|---:|---:|---:|---:|---:|
| 13 | 928,420,969 | 102,750,746 | 835,798 | 1,032,007,513 | 1,180,259,253 |
| 14 | 1,661,716,245 | 201,255,622 | 1,645,940 | 1,864,617,807 | 2,120,821,285 |
| 15 | 2,564,292,801 | 340,112,570 | 2,798,266 | 2,907,203,637 | 3,289,089,150 |
| 16 | 3,548,605,771 | 515,684,201 | 4,269,801 | 4,068,559,773 | 4,577,893,315 |
| 17 | 4,505,298,117 | 717,708,855 | 5,982,950 | 5,228,989,922 | 5,852,787,824 |
| 18 | 5,541,000,633 | 968,279,716 | 8,131,549 | 6,517,411,898 | 7,267,472,219 |
| 19 | 6,378,698,865 | 1,222,842,835 | 10,345,512 | 7,611,887,212 | 8,447,677,669 |

The seven bounds total **29.230677762 µG** against a
[reference](../../src/Uniform2754ChainRadiusProofJointShiftForecast.lean) of 32.736000715 µG. Including
[Spill](Uniform2754WorkerThreeSpill.md) through load 12 gives
**30.101084708 µG**. For the natural deck of
[Warm](Uniform2754WorkerThreeWarm.md), the remaining sufficient
condition is

    ∑ joined t ≤ 87.477821292 µG                 for 19 ≤ t.val ≤ 27.

The remaining references sum to 79.723104598 µG. Thus at most
7.754716694 µG of signed excess is available on these nine loads.
At their indices `joined` uses `measured`. Extending the subtotal
argument to them requires separate prefix checks.
[Last walk](Uniform2754WorkerThreeLastWalk.md) gives those checks
and bounds the nine loads by 73.612818956 µG.

## 1. Which rows to pair

Use the [settings for 13 to 15](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ9To15.lean) and those for
[16](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ16.lean), [17](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ17.lean), [18](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ18.lean) and
[19](../../src/Uniform2754ChainRadiusProofJointShiftReplayQ19.lean). Expand the same eight-stage sum as in Walk,
retaining the carry and spill from Spill §1. In the last block
let c denote the follower count **after** admission, s the
surviving count and r the number of due positions. For a fixed
front word, position and rear mask v take the front and rear rows
of Walk §3, preserving the choice of rear radius and invoice
limit. There are now two sets of rows.

| Front degree n | Rear degree e | Region | Front reserve | Rear reserve after the first |
|---|---|---|---:|---:|
| ≤12 | ≤12 | short | 170 | 104 |
| >12 | any | early | K | K |
| ≤12 | >12 | late | K | K |

Here K=max(104,32+6(q−1)). The [region tests](../../src/Uniform2754ChainRimQuote.lean) 189–196
are disjoint, including when both degrees exceed twelve. By
[high](../../src/Uniform2754ChainRimFeature.lean) 79–85 both of the last two rows take the same
Boolean flag. The reserve formulas follow from
[earlyK and lateK](../../src/Uniform2754ChainRimOrder.lean) 14–17, [advanceCost](../../src/Uniform2754ChainRimStack.lean) 35–36,
[the rear pair](../../src/Uniform2754ChainRimFeature.lean) 233–234 and [the other radius](../../src/Uniform2754ChainRadiusProofJointShiftBack.lean)
47–48. The first rear ticket still takes 12. Apply the region
test to the original degrees, before any overlap.

For each choice of reserve take the front maximum over
r≤μ≤min(2r,c). A due mask has at most four bits, so μ≤8.
The program checks each first row at all four positions for
0≤μ≤min(8,c), 0≤c≤q and both flags. Every term has zero fresh
count and degree at least one for these loads. Every front product
preserves both properties. There is no need to assume a positive
degree for μ outside this range.

With a fresh count a on the rear, h front flags and i overlaps,
put D=n+e−a−i. For a nonzero summand

    max(0,n+e−a−(q−c)) ≤ i ≤ min(h,e−a),       a ≤ c−s.

These limits are exactly those of [Menu](Uniform2754WorkerThreeMenu.md)
§5 together with D≤q−c. They imply D≥n≥1, e−a≤q−c
and c≤q−1. The sparse sums therefore need no row of degree
zero and can skip e−a>q−c before entering the overlap loop.
Both [Python](scripts/Uniform2754WorkerThreeMenu.py) and the
[native calculation](scripts/Uniform2754WorkerThreeHighWalk.cpp)
add the three disjoint contributions before rounding any fee.

## 2. Integer fields and the prefix

For [Six](Uniform2754WorkerThreeSix.md) §5 let R≤1445 be the
word count and L,H the two halves. At one, each half is at most
128R, so the combined factor L+H costs up to **256R**. The sum
of the absolute contributions to one phase of one signed
coefficient is bounded by

    16R (256R)^q < 2^(19q+17).

There are sixteen projection masks of mass R each. In particular
even the sum of both phases fits the 560-bit fields of
[TraceQuote](../../src/Uniform2754ChainWarmProofTraceQuote.lean) 21–46. In
[SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py) use
a smaller base B=2^(19q+18). For each projected word, first
multiply by the successive powers of H, then of L+H, then of
the center. Multiplication by a linear factor with coefficients
x,y is the integer operation z ↦ xz+Byz. Sum with the projection
signs. Extract the unique residue in [−B/2,B/2) and divide the
remainder by B at each step. The bound just proved identifies
the signed coefficient at every step. Take positive parts and
the two ceilings of Six §5 only after this extraction.

At each update evaluate [foldAge](../../src/Uniform2754ChainWarmProofTraceAgeIntake.lean) 14–18
at one as well as at 2^1024. Its value at one is below 2^1024
and equals the sum of the extracted digits. For l≤9 check the
sum of all decoded fees weighted by the input entries, plus
2^500, against 2^1024. This uses [Packet.bound](../../src/Uniform2754ChainWarmProofTracePacketCore.lean)
11–16 and [Flow.enough](../../src/Uniform2754ChainWarmProofTraceFlow.lean) 36–37. A missing input row
has zero sum. Every prescribed mass used for the young polynomial
is below 2^192. At most 2q+1≤39 such terms enter and
198+14q≤464, within the 590-bit allowance of Walk §4.

For the other signed coefficients use these field bounds.

* Each [tagged](scripts/Uniform2754WorkerThreeSixRank.py) or
  [final](scripts/Uniform2754WorkerThreeSixEntry.py) rank has
  absolute sum at most
  16R · 16 · 2 · 128 · 19^8 · (128R)^19 < 2^393.
  Use the sixteen masks, at most sixteen demands, two phases
  and a multiplier at most 16·8. The two falling factorials
  together select at most eight entrants. Each reserve uses
  two entrants and costs at most (128R)² by Six §2.
  Thus 448-bit fields suffice here. The script now uses 576-bit
  fields to also cover loads through 28.
* For the [last book](scripts/Uniform2754WorkerThreeMenuRank.py),
  2025 · (32400 · 4096)^19 < 2^524. This bounds each unsigned
  mask before the signed subset sum of Menu §4. Use 560-bit
  fields. For the source's multinomial packet, the combined
  mass of the three linear factors is at most 620000 in every
  row. Thus 2025 · 620000^28 < 2^550, as in
  [batch](../../src/Uniform2754ChainRimPack.lean) 139–154.
  The divisions giving the rank prices stay separate for
  each mask and survivor index.
* In the hot and cold polynomials every partial coefficient
  is bounded by 17^19 < 2^128. Compute the difference between
  full and quiet coefficients before maximizing. Both that
  subtraction and the preceding signed calculations are exact.

## 3. A normalized fee

Fix the front data of §1, a rear mask v and its limit. Write
F(n,0,h), H(e,a,l) for the corresponding integer rows, and
let y=h−i+l. Form B(D,a,y) by summing

    F(n,0,h) / 2^(42n) · H(e,a,l) / 2^(42e) · binom(h,i) · (e−a)↓i

under §1. This is the sparse sum in Menu §5 divided by 2^(84q).
Write P(v,j) for the integer rank divided by 2^500 and M for
the denominator in [Moments](Uniform2754WorkerThreeMoments.md).
Let T_j(y) be the terminal price in units of 1/M, expressed
as an integer. Divide the recurrence of Menu §5 by M·2048^N
to obtain

    S_j(0,E,y) = T_j(y)/M,
    S_j(N+1,E,y) = S_j(N,E′,y) + (8 if E>0 else 1) S_j(N,E′,y+1)/2048,
    E′ = max(0,E−1).

For hot degree x with exponents (t,h₁) and cold exponents
(u,l₁), put p=u+t, D=l₁+h₁ and C=c+x+u−h₁. The cold support
gives C+D≤q. We have j≤s+p and a≤c−s, so j+D+a≤q. Thus

    E = max(0,C−j−a),        N = q−j−D−a ≥ E.

This removes the maximum defining N. Since y≤D+a we have
j+N+y≤q. Also when j≥6 the terminal price is [y=0] by Moments,
and the recurrence gives the same indicator for every N,E.
We can therefore combine those j **after** the separate rank
roundings, at fixed v. The resulting integer fee is

    ceil( G D! / 2048^D · Σ_(v,j) P(v,j) ·
          Σ_(a,y) B(D,a,y) (c−s)↓a S_j(N,E,y) / 2048^a ),

where G=10^6 · 2^320. This follows by cancellation in Menu §5.
B is local to v. The sum does not take a common maximum over v.
The exact Python implementation also uses
4q−D−a−N=3q+j to move a common power out of each inner sum.

## 4. Directed rounding and propagation

[HighWalk.py](scripts/Uniform2754WorkerThreeHighWalk.py) supplies
the exact, nonnegative coefficients to the native computation
by rounding each rational up. A nonzero bound represents m·2^e
with 2^63≤m<2^64. Zero has its own representation. The initial
conversion chooses e by integer bit lengths and a comparison,
then takes a ceiling quotient. A carry of 2^64 is rewritten as
2^63 with exponent increased by one. The kernel uses the
following rules.

1. For a sum, move the smaller exponent up to the larger one,
   dividing its mantissa by the corresponding power of two and
   taking a ceiling. At a gap of at least 64 the replacement
   mantissa of a positive term is one. Add in 128 bits, and if
   needed halve with a ceiling and increase the exponent.
2. For a product of two positive numbers the exact 128-bit
   mantissa product lies in [2^126,2^128). Discard 63 or 64 bits
   according to the leading bit, adding one if any discarded
   bit is set. Handle a carry as on input.
3. Scaling by powers of two changes only e. Taking an integer
   ceiling does nothing when e≥0. Otherwise divide by 2^(−e)
   with a ceiling and normalize the resulting integer.

Each operation gives an upper bound on the same operation on
the represented numbers, including at a change of exponent.
The small factorial products are exact since 19! fits 64 bits.
The binomial update before division is at most 19·2^19.
For each fixed s the code forms the fees of §3, combines their
hot coefficients with the front weights, and takes the two cold
dot products of Walk §3. Every operation after the signed work
of §2 is monotone on nonnegative inputs. In particular rounding
the real expression upwards before taking a mandated integer
ceiling is safe, even if it increases that ceiling.

Use Walk §4 for blocks 1 through 7. A first block uses the
young polynomial, or the prescribed end at block 7. Later
blocks use the ordinary incoming polynomial. The latter is
expanded by multiplying its linear factors individually.
At fixed early and late exponents the continuation depends on
the former second age only through the surviving count and
its tag, which is set to zero when that count vanishes. The
older age enters the incoming polynomial but disappears in the
next window. This allows sharing these continuations after
the expansion. The two polynomials and the ordinary transitions
all have nonnegative coefficients. Backward induction gives
an upper bound for each stage.

The root at p=7 is zero. Its entry polynomial is one and no
nonempty demand can be met at block zero. With outgoing flag
zero the empty demand produces the forbidden zero output at
the first step. With outgoing flag one, the next demand must
contain bit zero. Block one has start position at least one
at each width, excluding this demand by the mask test of
[Six](Uniform2754WorkerThreeSix.md) §2.
For the other seven stages convert the resulting dyadic bound
to a rational, divide by the exact stage denominator, multiply
by the width weight and round up to billionths of a µG.
The three sums of these eight integers give the table.

## 5. Reproduction

From the repository root, with Python 3.11 or later and a C++20
compiler supporting 128-bit unsigned integers, run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeHighWalk.py 13 14 15 16 17 18 19
```

The driver uses `CXX` or `c++`, with assertions enabled. It
builds the kernel and transfers the coefficients in temporary
files. Each load prints its policy and moment digests, the 24
prices, a digest of the 21 non-root upper bounds and the sum.
The digest input for these bounds contains a decimal mantissa
and exponent separated by one space, with LF after each pair,
in width order 16,32,64 and block order 7 down to 1.
These are the digests of the upper bounds.

| q | SHA-256 |
|---:|---|
| 13 | `affde2769213b3c43b317f2efab61aac2ef78d1f8151020b12dc8a3a2cc393af` |
| 14 | `f9d2264e56217232ed12420bd47086bf1c3b88395cbf0f32ed35f5771814fa73` |
| 15 | `eb722ae8d3c6d2f425dc8700c1c01195a4e9dc09da022ed7cd58a6a55d845429` |
| 16 | `1ba7476382d41bfe2351a3436ac96a902ca4d559446b519a603e31543a1fb1ff` |
| 17 | `aaf120c96e835753fbad3b0017883370387a956f52dfa3931190604587b56a4c` |
| 18 | `f967e49a194b31bd7c75151fc08316f0423d2a6b8453afb25deeacd0cde3b722` |
| 19 | `ac44304ea68ec8e5b2f8ea1a85c0725be0f7792bb66c29a4cc756da141ff5b1d` |

The final line for the seven loads is

```text
total in billionths of a micro-unit 29230677762
```

For an exact integer comparison on smaller loads run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWalk.py 13
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeHighWalk.py 13
```

Compare the three lines beginning with `stages`. At load 13
all 24 bounds agree after rounding. The programs share the
prefix, rank, menu policy and ticket inputs. They implement the
fee contraction and the tagged walk separately. Agreement is
a check of these latter computations. The claim is a paper
upper bound under the stated inputs, without a Lean certificate.
