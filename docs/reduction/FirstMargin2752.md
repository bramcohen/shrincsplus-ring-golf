# Extra margin from one low first-date proof

The [FirstWindow2752](FirstWindow2752.md) comparison allows a
replacement for both the old PairBound and the guide-dependent
four retained layers. At the simultaneous closing cuts this is a
**conditional 1.076 MB packed midpoint** with zero μG debit if the
numerical target below holds. Risk is very high. No packed delta,
kernel run or successful end-to-end quote is claimed.

## Statement with no guide or history invoice

For each k : Fin 3 and 3≤q≤28 take D(q) from FirstWindow2752.
Choose nonnegative integer ticks p(k,q) satisfying the weighted
scheduled bound there. Assume Edge.late * 10^6 ≤ 1144. It suffices
for hM1 that

    Σ p(k,q) ≤ 3740923854.

Use 3721892153 instead for the zero-debit trade. The sum is over
the 78 pairs. There is no distribution of the charge into fixed
per-date or per-class allowances.

Here is a direct proof that avoids importing hM1_of_balance itself.
Unfold smallBill, tableCost and Alias29Balance.deepRate. Commute
the finite sums. The smallBill of each occurrence is already a sum
with commonPrice. Multiplying by 10^6 and 2^20 gives W times the
probability, by avg_mul and the definition of occurrenceCost.
Separate date zero, D(q), and dates 32 through 43.

* For q≤2 Major.zero applies throughout, since threshold is at
  least three. Thus the date-zero charge is exactly tableCost
  (edgeRow 0). Edge.checked pays at most 9.199 μG for that part.
* For q=3 omit 1..27 by the tiny argument of ChainPhysicalInvoice.
  Use the pointwise shape-three comparison fixedThree, split by
  deepSplit and use interiorTiny. Retain the four later dates.
  The other option is to include dates 1..27 in the q=3 calculation
  and pay them. This latter option also needs a numerical test.
* On the remaining D(q) apply the one-spill comparison separately
  for each pair and sum. The late sum is exactly Edge.late by
  definition. No outsideDelta, portfolio or signed ledger is used.

We obtain 10^6 smallBill(deepRate) ≤ 9.199 + Σ p / 2^20 + 1144.
Apply Alias29Balance.lowSplit and multiply by 5713/4002. For
the paired part retain primaryLowClosed and the identity

    (5713/4002) · 10^6 · x = (5713/4379) · Ledger2754.charge x.

At the larger target the result is at most
(5713/4379)·2786.815191 + (5713/4002)·4720.822 < 10375.
Insert this directly at the hM1 premise together with the separate
Heavy and security premises. Split out just the declarations used
from LocalFourM1 and M1. Do not import Receipt, LocalFourNatural,
PhysicalFour or guide-based inputs to prove this scalar estimate.
In particular do not construct CommonPairRows or a Due proof from
this bound. They contain more information.

The charge 9.199 remains external. The smaller target is the floor
of 1136.123 times 2^20 plus 2530580843. The two targets differ by
19031701 ticks, about 18.150 μG within Low. This is the same
headroom as the other low trades. These residual tick limits assume
the earlier subtotal already includes a full spill at q≥4.

| Assumed interior subtotal | Remaining at zero debit | Remaining at full balance |
|---:|---:|---:|
| 2132570680 | 1589321473 | 1608353174 |
| 2224525675 | 1497366478 | 1516398179 |
| 2530580843 | 1191311310 | 1210343011 |

Include a spill at q=3 if needed. The quoted spill formula vanishes
there. Do not combine the older numerical subtotals with another
grid or another stopping rule without checking them.

## Price after the other cuts

The script FirstMargin2752.py uses source f490388a8905af3ce8f8badea8637b0502dc5871
and the v13 R4 stage from 8d62cda3ff2124a9b26f7bf76a2dd6fb7d263c97.
Export the module graph using tools/build.py header_imports as JSON
from module name to [raw source length, imports]. Supply as the second
argument a JSON object whose src field maps each module to its R4 byte
count at certificate_reduced plus Images2752, before literal recoding.
The matched total is 53402544 B in 14398 files. Run python3 -I -B.
Stdout SHA-256 is df7854ed9b66e5720939f4269d06375db0e461e715de044ab00caeda5c3a7e20.

Start with H/L/B/K/C, the named front split with its four keep roots,
OutsideTripleOwnerKeepTotal, ChainWarmFour and JointShiftDeck cut.
Keep CertificatePrice. With and without the two signer roots cut,
the extra proposal retires the same 1291 modules, 4675412 raw B,
3539369 R4 B. It returns 138 modules, 489024 raw B, **398002 R4 B**,
including the First and edge suppliers listed explicitly in the script.
No credit for separately removing the Lag or Warm roots. Cutting the
incoming edge to ChainRimPostLagLoad becomes redundant once all its
consumers leave. Do not count that edge again.

Use the matched R4 conversion 39659039/53402544. Charge the full
return and apply a realization fraction to the outgoing bodies only.
The net estimates deduct a separate packed replacement allowance.

| Fraction | Replacement B | Net packed B |
|---:|---:|---:|
| 60% | 800000 | 481519 |
| 75% | 600000 | 1075792 |
| 90% | 400000 | 1670066 |

The midpoint could spend 250 KB for new physical estimates and
window/continuation arguments, 250 KB on row generation and checked
arithmetic, and 100 KB on adaptation, keeping the surviving common
First and sieve definitions. These are allowances. At the same
midpoint, keeping CertificateJoint leaves 254865 B net. Keeping
LocalFourNatural gives a loss of 70921 B. Restoring ChainRimLedger
gives 686740 B net. Restoring just the old guide gives 784230 B.
If H and its S1b path were already retained the incremental midpoint
is 1085367 B, and keeping both H and L makes it 718802 B. Those
comparisons change the starting closure and cannot reimburse the
missing H or L cuts themselves. Additional retained proof imports
and intervening compactions require a new graph comparison.

## Outstanding tests

The numerical supplier must bound the entire dated schedule. The
window test alone says nothing about the price of the four retained
dates. Check the separate cap vector, the nontriple guard addition,
the flag-carry and terminal rules on those dates, and the small-load
branch of the sieve. Show the actual new imports of the proof of
these facts. If the required CommonPairRows or history machinery
returns, the midpoint no longer applies.
