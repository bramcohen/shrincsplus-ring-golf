# Checks on F, R2–R3 and R10 at 307807da3

## F — which execution pays which requests

The 380723 credited in [FirstFill](SignLogFirstFill2752.md)
is the leaf prefix of each successful **sign**. Independently
[KeygenCallFloor §1](KeygenCallFloor2752.md) takes the 380723
leaf calls of **keygen** and continues through the first parent
call and its store. Its loader adds zero, giving 380724 once.
The signer proof omits its later tip and parent work.

Index the actual signing request list by chronological occurrence.
At each cut let n(s) be the length of the prefix ending at that
occurrence of state s. Maintain it by adding the next segment's
length, including segments given zero credit. If s precedes t
the segment is the half-open interval [n(s),n(t)). State equality
on a later retry never resets n. Starting at the HT3 leaf return,
the scan induction appends a nonnegative length for each skip and
each entire failed attempt. On the first visit reaching the ring,
the HT2 leaf exit precedes its search return and the HT1 entry by
the handoff. Likewise the HT1 exit precedes HT0 entry and the HT0
exit precedes the ring entry. Thus each credited interval ends at
or before the next interval starts. Induction by concatenation gives
the sum even when packets repeat. No call from a discarded attempt
is needed as a lower-build witness.

Per issue the suffix consumes 26·119808+1=3115009 positions.
Subtracting this from 3217187 gives 102178. Put
L=a+v+3115009r. The retained bound is L+380724+102178r≤Q,
so L+7≤Q, whence L<Q−6 in naturals, also for r=0.

## R2 and R3 — the two different tail terms

In [IssueBuckets §2](ReaderIssueBuckets2752.md) the previous
left bit length was for the unshifted numerator. With the factor
2^v included the exact lengths are

| Row | Before shift | v | After shift | Right |
|---|---:|---:|---:|---:|
| Owner | 67492 | 191 | 67683 | 67684 |
| HT0 | 73647 | 159 | 73806 | 73806 |
| HT1 | 58194 | 85 | 58279 | 58280 |
| HT2 | 71267 | 79 | 71346 | 71347 |

At HT0 compare the integers themselves since lengths tie. In
fact the shifted numerator is below 9/10 of the right side.
The term 2^−87 is Cover.remainder_le in
[JoinTails](../../src/Uniform2752JoinTails.lean), the existing
incomplete-block remainder in the shortage proof. The extra tag
comparison uses 2^−98 for incomplete residues and 2^−79 as a
common upper bound on all three HT collision-count tails, including
HT1's 2^−85. No table entry v=87 is assumed.

R2 as cited in WrittenCoverage uses [LocalRows §§2–3](Uniform2754WorkerThreeLocalRows.md)
and ReaderFirstPass. That short predicate tests shortage and
repeated retained values only. It does **not** include the bucket
stop. Add the test once there as in IssueBuckets. The separate
[LogCap root child bucket](Uniform2754WorkerThreeLogCap2752.md)
already prices overflow at the enlarged lengths. When using that
estimate for the same event one may restrict it to the shorter
prefix and replace the additional tail by its bound. Do not add
both estimates for the same stop.

## R10 — all rows

Unfold [kind and miss](../../src/Uniform2752CoupledDeepRule.lean)
with AllSites. For every j<45 and every site, at e<cap j the
required input is the same site's degree e+1. Its row j is
strictly below 45, so its law is C, including when e+1=cap j.
At e=cap j both inputs are at row j+1, degree zero. For j≤43
these are below row 45. For j=44 these are row 45 degree zero,
also C. At e>cap j the kind is out. At j=45 the cases e≤32,
33,34,35 and above 35 give respectively C, W, low, seed and
out. At a pair miss take the first unavailable side. If all
inputs are available there is no input charge. Every quarter
uses the two row-two zeros with C. This covers additional sites
as well as physical ones.
