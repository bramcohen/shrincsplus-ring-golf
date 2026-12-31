# Estimates and trade candidates for the low bill

This is the pricing key for the five rightmost columns of
[LowBillCensus](LowBillCensus2752.md). The rows describe
alternative designs. No time or memory estimate is a measured
full check. No margin is reserved by this comparison.

## Security accounting

Use [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
with the same sheet as [LowBalance](../../src/LowBalance2752.lean).
It requires F+J+L≤4711.5 and separately allows the fixed 0.123
correction on the retained side. The three internal working
caps are 1136, 4271/2 and 1144. Thus

    4711.5 − (1136 + 2135.5 + 1144) = 296 μG.

This uses the conditional interior result at 6.2 **before** the
weakening at 6.2.4, which would give J=2530580843/2^20.
With the latter J the spare would only be 18.150044441222... .
To move any of the 296 between bills, apply hM1_of_balance
directly with revised internal bounds, preserving the fixed
external conclusion. This requires all physical and price
proofs of the tighter route. Do not count the two balances
together. Check that no other account spends this same room.

In the μG column 6 is the external cap. Rows 6.1–6.3 record
the three internal caps on the F,J,L scale. At 6.1.2 the
26 entries are pairTicks/10^6. At 6.1.3 the 69 entries are
widthTicks/10^9. The latter subtotal excludes the three small
payments listed in 6.1.1.3.3. The installed sum before the
fixed correction is 1131.420933979, leaving the additional
4.579066021 in [RetainSharedBudget](RetainSharedBudget2752.md).
Hence 300.579066021 is the conditional joint spare at these
original charges. It cannot also be applied to each branch.

At 6.2.3.2 the 75 rows use the individual cs75 limits divided
by 2^20 **before** the 257/256 handoff and spill. Their sum
is 2220768243/2^20. At 6.3.1 use the direct and incomplete
tick subtotals plus the separate 89609654 projected ticks,
as in [LateDirectPlan](LateDirectPlan.md). Numeric parents
include their children. References with @ mean the referenced
bundle already pays for the item. A dash marks a quantity
outside the row's purpose. Decimal estimates are for ranking.
Use the integer limits in the proofs.

## Resource scenarios

Use the three disjoint file sets from
[LowBillDimensions](LowBillDimensions2752.md) for source.
Treat these as rough exposure before removing unused files.
The following proxies give a common first ranking when no
complete build is available. Each price estimates a different
dominant loop, excluding other costs. Use two passes as a
sensitivity assumption for checking and replay.

* Retained. Direct uses (3505104+14246888) products per pass
  at 37 μs from [DirectFoldCost](DirectFoldCost2752.md) and
  SourceDirectTransform2752. Walk uses 9946350 vector applications
  per channel, stage and width, times 6·6·3, at the 30 μs
  assumption of SourceRankEnvelope2752. The two Source notes
  are at 16e20263b. Round to 1314 and 64453 seconds. This
  describes the dense baseline, omitting narrow Walk, terminal
  setup, and proof overhead. For a memory stress scenario split
  at 65536 iterations of the 4096-step stride-768 probe. Even
  charging the entire sampled peak 16 times gives 6.99 GiB.
  Use 7 GiB as a planning guess. It does not bound a full
  supplier including imports or tables.
* Interior. At 5 μs per scalar product and 391919734 products
  per pass, round to 3920 seconds. This is an assumption,
  including neither generation nor the sieve. Use 6 GiB of
  setup, comparable to the largest isolated late module,
  plus four times the 314376832-byte dense payload for a
  100-case shard. Round up to 7.2 GiB.
* Late and fold. Use twice the approximately 3000 seconds
  and the 6112 MiB peak of the isolated prefix checks in
  [LateDirectRateCache](LateDirectRateCache.md), rounding
  the peak up to 6 GiB. This is only a partial alternative
  workload. Invoices, incomplete and openings are unpriced.

The common shell at 6.4 is included with late and fold.
Every source, time or peak reference is to one of those
bundles, except direct and Walk time which have separate
contributions. The ledger targets remain 1048576/2097152/1572864
bytes and 1400/2700/2100 seconds respectively, with 10 GiB
per process. These scenarios cannot certify the gates.

## Trade assumptions

1. Direct prefix. At n≥6 drop late distinctions using
   [DirectOpenRanks](DirectOpenRanks2752.md). Saving
   (438138−154155)·8 products at 37 μs twice gives 168 s.
   Use +0.1 μG as a provisional price, against +0.014473
   observed through q=24, and allow 20000 additional source
   bytes for the comparison and diagonal substitution.
2. Walk rank and hot cap. Use h=6, α=5, T=1 from
   SourceRankEnvelope2752 and SourceHotCap2752 at 16e20263b.
   At the same assumed rate the saving on broad applications
   is (9946350−186484)·108·60 μs, about 63244 s. Allow
   95000 bytes for both arguments, the high end of their
   source estimates. Provisionally price at +2 μG. Load 22
   cost +0.075371802 μG and there are 23 loads. A full
   numerical check is required. This large apparent saving
   depends on the dense baseline, and cannot be counted as
   credit against an already reduced allocation.
3. Interior. The strict binary profile of
   [InteriorCheap](Uniform2754WorkerThreeInteriorCheap.md)
   has 2278702757 ticks including spill. Even scaling the
   whole amount by 257/256 yields less than 2182 μG. Allow
   +47 above 2135.5 subject to the changed handoff and a
   new source check. Guess 42 s saved if one operation
   disappears at each of 4253485 charged steps at 5 μs
   twice, and 15000 bytes from a simpler exclusion proof.
   This is an alternative to changing the selected bands.
4. Late. In the shared cached route use nine stored significand
   bits instead of eleven. In the rounding argument of
   LateDirectRateCache substitute 512 for 2048, 1024 for 4096
   and a=513/512. All nonzero exponents require a pre-round
   mantissa above 512. The carry still encodes 512 at the
   next shift. Use the same induction on remaining blocks.
   The old per-cell ratio gives a worst-case factor
   (513/512)^11·991799/1000000 < 1.013317 on high openings.
   Applied even to all 707275168 high direct ticks this
   adds less than 9 μG, so reserve 9. Use the scaled high
   comparisons through the positive weighted sum and enlarge
   the late cap explicitly. Keep the low, projection and
   incomplete charges unchanged. Confirm that exponents still
   fit and recheck the decoded rates before adopting it.
   Saving two bits on 324155 codes removes about 162077
   hexadecimal bytes before overhead. Assume no timing gain.
   This is incremental to selecting the shared banks. The
   old 66 caps need not hold individually.

All additional source allowances and byte savings except
the code payload are estimates. A positive byte change is
an expense. The options concern disjoint loops but their
numerical costs must still be checked together.

For the partial direct observation use DirectOpenRanks2752.py
with --load q and trial 6,0,0, q=3..24 ascending, retaining
the numerical reporting lines only. SHA-256 with LF is
`fba3e7b80487557ea32b6722d027b50416d0fec9effabd9ff740ac056c75bc41`.
The replay shares books and terminal inputs across loads.
