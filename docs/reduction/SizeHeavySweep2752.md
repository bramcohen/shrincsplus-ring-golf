# Extending H-pad to Sweep

## Approach

Use g6r7's H-pad argument below load 46 and a weaker event at
endpoints from 46 onward. Keep the same bothRate bound as in
HeavyBillParts.both_le. This uses the internal Heavy room identified
by Codex Cedar on #629. These alternatives overlap H-pad and one
another in full. They give no extra budget to the other bills.

## Estimate

Run `python3 -IB docs/reduction/scripts/size_heavy_sweep_2752.py`.
All table figures are measured by exact rational arithmetic on the
tables at 2a3215ed5da29177fb4c67402fa3bcd2501de380, conditional on
the extension bounds below. Each row specifies the entire retained
Sweep load set, restricted to live widths. The original omission set
below 46 is 33,35,37,39,41,43,44 for First and Middle, keeping Final
at every load. The joint set omits 34,36,38,40,42,43,45 for all
three families. The exclusions column counts forbidden owners per
added ticket below the Sweep boundary.

| Set | Exclusions | Sweep endpoints | Width rows | Donor triples | Extra ticks per-copy | Extra ticks pooled | Direct margin pooled |
|---|---:|---|---:|---:|---:|---:|---:|
| Original | 4 | 46,48,51,55,59,63,68,72,73 | 24 | 192 | 123573942 | 121195306 | 4093912 |
| Joint | 4 | 46,49,53,58,63,68,72,73 | 21 | 168 | 118848927 | 116781058 | 8508160 |
| Original | 4 | 47,49,53,58,63,68,72,73 | 21 | 168 | 126790041 | 124411405 | 877813 |
| Original | 3 | 47,51,56,62,68,72,73 | 18 | 144 | 125374142 | 123106064 | 2183154 |

The third row keeps the original H-pad premises and all Final checks.
Estimated kernel work removes 57 of 78 Sweep row checks and 456 of
624 donor triple checks if the generator and dispatch both restrict to
retained rows. It adds symbolic extension, finite averaging and small
rational comparisons. No time or RSS measurement is claimed.
The six width-specific Directed and DonorCert files plus WaveBooks
measure 96,761 raw UTF-8 bytes combined. All widths still occur and
the shared checker stays. Credit zero incremental packed bytes.

## Worked price argument

All amounts below are in ticks of 2^-20 μG. Apply large_cut at the
union before the fixed large_note comparison. The measured integer
limit is floor(2^20 (71358/100 − 109 × 4002/4379)) = 643788026.
The original four ceilings sum to 520025277. The two price revisions
at width 32 and load 29 subtract 1518252 and 29459. Add spillTotal
of 21242 once. This gives the direct baseline 518498808 and room
125289218, versus 123762749 with the legacy baseline. Load 29 is
always retained and never used by a smaller load.

For each omitted q take the next retained r at the same width u.
The endpoints 68,72,73 ensure this exists. In W(q)/W(r) all factors
except pooled cancel. For r at least 46 use union_le_regular at q.
Event.regular survives arbitrary added helpers. For valid preserve
Joined via Event.joined_mono and copy any GoodSend witness. Copy
the witnesses for GuardS, GuardT and either GuardR or each GuardX.
Event.monotone itself proves a statement for covered, which allows
an exception at the initial date. Use the strict valid condition
from regular instead. Average over the extra independent helpers
and the unchanged target. Thus charge W(q)/W(r) times sweepTicks
at r using LargeDirect.Pointwise.sweep. This works even at q = 45
in the joint row.

For r below 46 assume the H-pad extension bound for each deepAt
date. Multiply W(q)/W(r) by (u/(u−e))^(r−q) for e exclusions.
Apply this coefficient to firstPrice plus midPrice and the weighted
middle spill at r. In the joint row include the sum of all eight
dateCap entries there too. In the original rows leave the Final
contribution at q unchanged. Subtract the replaced ceilings at q,
leaving the baseline spill fully charged. Sum over widths and omitted
loads in each interval, rounding up once per interval.

For the per-copy calculation use 21242 in place of each copied
weighted spill. For the pooled calculation omit that term during
interval rounding. Group the copies by (width, r). Each group's
coefficient is the sum of the copy factors in that group. Multiply
the largest such sum by 21242 and round up once. This suffices
because W and every summand of middleSpill are nonnegative and
spillTotal bounds their weighted sum. Taking the largest individual
factor would miss multiple copies at one endpoint.

Gaps include the finite averaging and regular inclusion in Lean,
the H-pad extension for deepAt (the last row additionally uses
Cedar's three-exclusion refinement), the weighted regrouping, and
restricted endpoint dispatch through all physical checks. The
current all-load Pointwise and HeavyInputs fields cannot simply
be instantiated from the retained endpoints.
