# Checking the interior in 21,114 bit lanes

**Projected J ≤ 2,273.23 µG with 15-bit dyadics, <2,135.5 µG with
exact [Fold](Uniform2754WorkerThreeInteriorFoldPlan.md) arithmetic.**
The advance alone costs an estimated **123 million Boolean operations**
on 2,640-byte naturals at full occupancy. Nine products, nine additions
including row reduction and two maxima per entry give 32,834 gates
times 79 million entries divided by 21,114. That allows 293 µs per gate
if the advance takes all ten hours. Padding, tariffs, mask contraction
and kernel overhead remain unmeasured.

## Lane layout and circuits

Bit i of natural X[r] holds digit r of Fold case i in enumeration
order (width, load, branch, exit limit, first date), omitting triples
before the first supported date minus two. Use AND, XOR,
OR and complement by XOR with 2^21114−1. Prove correctness at testBit i.
Broadcast constants. Mask support, dates, exit tests and free or forced
modes from the case indices. Loop over common block, flag, count and rank
indices once. Reuse the marked contribution across both continuations.
Keep separate maxima for the two tail continuations.

Encode zero with exponent code zero, otherwise M·2^E with 2^14 ≤ M < 2^15
and biased 16-bit exponent. Reject out-of-range results. For positive
a/b check (M−1)·2^E b < a ≤ M·2^E b by clearing powers of two.
Preserve zero exactly. Gate counts below are design estimates.

* **Max, 217 gates.** Select x over y by y XOR (t AND (x XOR y)).
  Scan low to high starting g=0. On unequal bits replace g by the
  current x bit. Put exponent above mantissa. Select by final g.
* **Product, 2,200 gates.** Generate 225 AND planes. Compress triples
  with p=x XOR y, sum=p XOR c and carry=(x AND y) OR (p AND c)
  with only carry moving to the next column. Ripple the last two rows. Bit 29 selects
  right shift 15 or 14. Add that shift to the sum of exponents.
  OR discarded bits into sticky, increment on sticky and renormalize
  a carry to 2^14 with E increased by one. Mask zero inputs.
* **Sum, 1,400 gates.** Order by exponent. Subtract by complemented
  addition with carry-in one. Conditionally right-shift the smaller
  mantissa by 1,2,4,8 from the difference bits, accumulating discarded
  bits in sticky. Any higher bit discards the whole smaller mantissa.
  Add the aligned floors. On overflow shift once more, OR the lost
  bit into sticky and raise E. Round up once as above. Pass through a
  lone nonzero. Fixed power-of-two ceilings also use shift and sticky.

## Rounding certificate

Keep pricing, exclusions, rank fields and sieve choices exact. Start
rounding at nonnegative factors. Omit Fold's intermediate upward
boundary ceilings. This only reduces the reference sum. With
R=1+2^−14, each conversion costs one power of R. Product depths add
plus one. Addition takes the larger depth plus one. Maximum and
selection take the larger depth. These rules follow by monotonicity.

Allow 24 converted factors per block term besides its continuation
(14 extras, four fees, law, front and scales). Balance reductions.
Even 29·15·19·5·16·13·2·2 alternatives take under 32 binary levels.
Check the actual circuit against 40 addition levels per block and 56
further depth for guard and initial weights. This gives depth
11·(48+40)+56=1,024. Finish with exact spill and case ceilings.
The split baseline gives (2239197523·R^1024+21114)/2^20 < 2273.23.
The checker should bound its new sum directly.

**Pilot.** Time b=3 with all flags and coefficients, then b=0 and a
forced day. Record active lanes, peak memory, and kernel reductions
including transposition. Check sharing before scaling up. If gate
terms unfold repeatedly the arithmetic estimate will understate cost.
