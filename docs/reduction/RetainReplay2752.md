# Reusing the adjusted plans at 2,752 bytes

Use X (installed) and Z (warm) from [RetainCost §2](RetainCost2752.md).
Here is a partial comparison and a work estimate for the remaining
one. All prices are in µG. Assume the small warm numerical witnesses
of [WarmCharge §3](WarmCharge2752.md), the moment identification
below, and the natural terminal bound 103.713903664. There is no
Current hypothesis.

* Loads 3–8 cost at most 65.841676077 on X. Reuse the six Z
  witnesses without replaying any installed menu.
* This leaves 1262.444420259 for loads 9–28. The corresponding
  warm allowance is 953.509110094, leaving 308.935310165 extra.
  **The high-load inequality is open.** Recompute the installed
  upper price itself and compare with 1262.444420259. One need
  not bound a difference of two physical prices.

## Small witnesses

For a fixed q let M be the multiplier in the table. Let I(c,y)
be [initial](../../src/Uniform2754ChainWarmProofTraceSleepRates.lean).
Use [the moment recurrence](Uniform2754WorkerThreeMoments.md)
to degree 16, assuming agreement of the stored numerator with
that recurrence through c+y ≤ 16 for c < 6. For c ≥ 6 use the
pulse at zero. With E forward shift define G(v) = 2048 + v E.
The [check](scripts/RetainReplay2752.py) verifies

    G(8)^n I(c,y) ≤ M G(4)^n I(c,y)

for 0 ≤ c ≤ min(6,q), n ≤ q−c and **every** y ≤ 2q−c−n. It
compares integers before dividing, including zero cases. For c > 6
the pulse is invariant apart from the common power of 2048. Apply
a further product of r low and hot operators G with r+n ≤ q−c.
Its coefficients are nonnegative and at input y ≤ q it uses only
shifts through y+r ≤ 2q−c−n. Hence the same multiplier works
when n medium factors are replaced by hot factors inside any
such product. Divide out the common 2048 powers and denominator.

| q | M | Cumulative installed upper |
|---:|---:|---:|
| 3 | 6.418 | 0.000946816 |
| 4 | 7.957 | 0.298167096 |
| 5 | 9.400 | 3.707681789 |
| 6 | 10.897 | 11.018219904 |
| 7 | 12.498 | 60.424583921 |
| 8 | 14.224 | 65.841676077 |

Here is why these ranges suffice even for the full masked sum.
Unfold [pooled and close](../../src/Uniform2754ChainRimOffsetAction.lean)
on a sound state. Write k for the initial lit count plus the first
activations, j for the first output and b for second activations.
The first scan gives j ≤ k ≤ q. Discard the true tag at j=k
by Accounts.stop. The second state is sound by Sound.advance,
with lit j and age one k−j. In the second scan write a for the
unactivated age two count. By [Reach](../../src/Uniform2754ChainRimGuard.lean)
we have j+b+(k−j)+a ≤ q. Both scans satisfy Reach by the range
argument in planOrder. Thus in [terminal](../../src/Uniform2754ChainRimOffsetTerminal.lean)

    c ≤ j+b ≤ k+b,   C = q−k−b ≥ a,   H = q−c−C+a ≤ q−c,

where c is the final live count. In a sleeper term with masked
degree p and hit count i, the number of operators is

    max((q−c)−(p+s), H−i−s) ≤ q−c

with natural subtraction. This follows by adding the two list
lengths in [sleepers](../../src/Uniform2754ChainRimDormant.lean).
The warm list splits the second count between hot and medium.
The masked index y ranges through q, so the comparison applies
even without proving triangular support of the menu coefficients.

All entries of five have nonnegative weights. Distribute through
aggregate and the factorials. For p ≤ C and y ≤ q the required
coefficient of the polynomial product has index at most (q+1)q+q.
Every contributing coefficient of either factor is nonnegative
by [Library.Ready and Bounds](../../src/Uniform2754ChainRimDominates.lean)
using sharedReady, since k, the limit, s and the overlap index are
all ≤ q. Hence each installed word is at most M times the warm
word. Taking max with zero preserves this comparison. So do
lastStep and pairedStep by Accounts.last and safe and the
nonnegative scan weights. Apply pairedOrder through seven rolls,
using linearity to pull out M. The initial zero and nonnegative
root and load weights give the same inequality for the load
price. Multiply the individual warm witness ceilings and round
each upward to a billionth for the table.

A uniform ratio is expensive above load eight. In the full loop
take k=2, j=b=s=c=y=0 and p=q−2. Only lag zero survives. Since
I(0,0)=I(0,1)=0 and I(0,2)>0, the installed anchor is exactly
four times the positive warm one. Even this lower bound on a
signal-only multiplier makes scaling all high-load ceilings fail.
It says nothing about the mass carried by that row.

## Installed replay above eight

Use the schedules, width basis, panels and fee arrays in
[WarmCharge §3](WarmCharge2752.md). The following gives the arithmetic
for the replacement, conditional on porting the warm majorization
argument to installed sleepers. It does not assert that the old
cash equalities or the old two pooled fields remain true.

At [SleepShift](../../src/Uniform2754ChainWarmProofTraceSleepShift.lean)
use PackedRow.kernelSix and the same split of the five blocks.
In delayed replace the two final counts k−min(k,t), min(k,t)
by 0,k. This follows directly by expanding the installed list.
In standbyLag write l for recent minus recent hits. On the
supported terms c ≤ j+b, j+s ≤ k, k+b+p+l ≤ q, set

    N = s+p,   L = q−k−b−p,   R = k+b−s.

Then H−i−s = R−c+l and the remaining low count is L−l.
The new [thermal](../../src/Uniform2754ChainWarmProofTraceLagSparse.lean)
has counts (L−l,0,R−c+l). The sum is q−N−c. Thus
[allHot](../../src/Uniform2754ChainWarmProofTraceLagHornerPoolHot.lean)
still applies with the very same right side. Keep debt and
over-cap late contributions unchanged as **upper bounds**.
Keep the same totalBand tests since priceBand uses neither
the signal nor its envelope. For k+b within cap and k+b+p ≤ q
replace just the signal entering costRead. The case c > j+b
has zero panel coefficient by bill and the packing check.

Write a(l) for readings (L−l) 0 (R−c+l) c y for 0 ≤ l ≤ L.
The scaled signal is S a(l) for S = 2048^(N+c), then zero.
Precompute the largest of zero and the fractions

    (a(l)−a(0))/(2^l−1),   1 ≤ l ≤ L,

by cross multiplication, obtaining u/v. Return rise zero for
u=0 and floor(Su/v)+1 otherwise, then anchor max(Sa(0),rise).
This is exact by [Envelope](../../src/Uniform2754ChainWarmProofTraceLagHornerEnvelope.lean)
since floor preserves order and the zero tail cannot increase
the maximum. Do not round before scaling. The tuple
(L,R−c,c,y) suffices for a and u/v, **even across loads**.
For any such key at q choose k=R, b=s=0, j=c and p=N+28−q
at 28. The cap is nondecreasing and this realizes the same key
with y still in range. Thus the largest load contains every key.

For fixed q,m,v,k,b,s,p group j by fee key n. Keep j separate
through load 11. From load 12 use [shared](../../src/Uniform2754ChainWarmProofTraceLagHornerAnyShare.lean):
n is zero except at v=4,8 where it is j+b through five and
10 thereafter since j+b ≤ cap ≤ 9. For each key and c sum

    (k−j)↓s · readBand (priceBand ... flag) v c

over j ≤ k−s with that key and c ≤ j+b, once per flag. Here
↓ denotes the falling factorial. For each y multiply the false
sum by anchor and the true sum by rise and charge their sum
against the fee for n,y. This is distributivity in
[loadedRead](../../src/Uniform2754ChainWarmProofTraceLagHornerLoopPay.lean).
Neither envelope depends on j on this support. Group after
decoding, with no claim of extra packed digit space. The high
part of the replay must still include debt and late terms
with the distinct guards in [WarmFold §2](WarmFold2752.md).

## Cost and choice

Run from the repository root with the pinned FourReceipt Git objects

    python3 -I -B docs/reduction/scripts/RetainReplay2752.py

The structural counts use all 15 first and 16 second masks,
one width-combined replay per load, before zero pruning. A
contraction position below is one pair of flag contributions
at fixed y,c and other row indices. Panel inputs count
(q,m,k,j,b,p) before flags. Envelopes count supported entries
with c through min(6,j+b), after sharing.

| Work | 9–11 | 12–28 |
|---|---:|---:|
| Panel inputs | 24,570 | 681,750 |
| Warm envelopes | 6,510 | 404,117 |
| Installed envelopes | 2,506 | 110,439 |
| Contraction positions before grouping j | 13,852,800 | 1,403,609,280 |
| After grouping | 13,852,800 | 639,405,630 |

Across 9–28 together the 112,945 scaled envelopes use 14,000
distinct slope keys and 106,351 positive-lag candidates. Stream
by load or slice. Even one 4096-bit integer for each scaled
envelope would take 57,827,840 bytes, over 32 MiB. The script
also exercises grouping and the slope formula on synthetic
integers. It does not evaluate the full contractions.

Prefer this reuse over the literal 312 Ready plan expansion
in [RetainCost §3](RetainCost2752.md). The installed replacement
fits in the existing warm computation and even reduces the number
of distinct envelopes. The 653,258,430 positions are work for
one replacement pass, not the full build or a count of additional
operations if the warm pass is replaced. Timings, serialization,
peak memory, the installed cash proof and the high price remain
unverified. If both prices are wanted, reuse panel and fee inputs
but evaluate the two envelopes separately.
