# A uniform heavy bill without the exceptional load certificate

## Decision

The largest single exceptional proof in the forecast is the width 32,
load 29 supplier in 3.2.3. Try covering this cell with the same
source and tariff argument as the other 50. Retain the first 26 dates
and the next ten dates separately. It is enough to prove the **old**
48351916 and 1397158 tick ceilings there, with the marked middle spill
still external. This removes the need for an extra exit at four.
Simply deleting exit four from the recorded proof leaves the other
eight endpoints and their physical justifications outstanding.

This note proves the alternate consumer and the accounting, conditional
on the physical estimates. The main uncertainty is whether the uniform
producer is small enough. No bytes or time booked.

## Which estimates would suffice?

Use the namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort,
with Finset, Contacts, Paths, Batch and MiddleBand open as in
Uniform2752LargeRetained. The two local goals, for k = 1 and q = 29,
are the following Lean propositions.

```lean
W 1 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
    deepAt j 1 29 a r ∧ allowed (physical 1 29) a r)) +
    spillS (Event.width 1) 29) ≤ 48351916

W 1 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
    deepAt j 1 29 a r ∧ allowed (physical 1 29) a r)) ≤ 1397158
```

They differ from Recorded.first_bound_of_tables and
middle_bound_of_tables by 1518252 and 29459 ticks respectively.
At every other live load below 46 use the same propositions with
the relevant k, q and firstOriginal or middleOriginal. The lists
in Uniform2752LargeOriginalCaps use index q − 29. By below_eq the
entire domain is three widths and the seventeen loads 29 through 45.
[RetainedRows §3](RetainedRows2752.md) describes the common calculation
before the split. [HeavyReview](HeavyReview2752.md) compares the
unsplit middle ceilings. Neither supplies the missing integrated
producer. In particular HeavyFirstMiddle2752 at aa5d12e5a asks for
a Bounds witness and proves the revised midPrice. A proof of the
larger original bound cannot be used as that witness unchanged.

## Consumer proof

The following statement uses the existing LargePort definitions. It
allows summed changes in any row, without choosing which row pays for
an endpoint adjustment.

```lean
theorem heavy_from_totals (s e m d : ℚ)
    (hs : (∑ k : Fin 3, above (fun w q => W w q * unionProb w q) k) ≤ s)
    (he : below (fun k q => W k q * mass (range 26) k q) ≤ e)
    (hm : below (fun k q => W k q * mass (Ico 26 36) k q) ≤ m)
    (hd : below (fun k q => W k q * mass (Ico 36 44) k q) ≤ d)
    (budget : s + e + m + d ≤ 643693341) :
    10^6 * largeBill coreHeavy ≤ 71358/100
```

Apply large_rows from Uniform2752LargeCut with A = keepAll and
the four displayed bounds. Unfold above, below, W and mass. In
the early row the complement of keepAll is empty, so its indicator
is identically zero and both finite averages are zero. The conjunctions
with keepAll reduce to their first arguments in the early and middle
rows. Sweep and last dates match directly. Thus the deep part is
at most (s + e + m + d)/2^20. Rewrite coreSplit, distribute the
positive multiplier and apply HeavyBillParts.both_le. The remaining
rational comparison has positive difference

    71358/100 − 109 · 4002/4379 − 643693341/2^20
      = 357437277/3958374400.

To derive he from the 51 first estimates use early_unrestricted as in
heavy_of_retained, then below_mono and firstOriginal_sum. This gives
390492639. The first spill was already included. For hm use unrestricted
with physical_counts, W_nonneg and the retained estimates. For each
row this adds W k q times middleSpill k q to the original ceiling.
Apply below_mono, below_add, middleOriginal_sum and spillTotal.
This gives 9286386 + 21242 = 9307628. All multiplications of inequalities
use nonnegative W. No positivity of an adjusted residual is needed.

**Why change the consumer?** The old first ceiling 390492639 exceeds
the 390189042 conclusion of LargePort.rest by 303597. The middle ceiling
9307628 exceeds 9286386 by 21242. Taking those upper endpoints gives
a counterexample to both numerical implications. Using large_rows
directly avoids the two invalid weakenings.

For [H221](GateVerdict2752.md) the allocation in ticks is

    5801368 + 390492639 + 9307628 + 3 + 236771465 + 1320238
      = 643693341.

The extra three ticks require the changed endpoint comparison. The
last term requires the changed date comparison. The theorem only
uses the total. Returning to the unsplit prices costs 1547711 ticks
against the tight split and zero additional ticks against this H221
scenario, which already includes that change. The 51 local goals
above cover the unadjusted prices. Any changed row needs its own
adjusted bound before summation.

## Reach test and break-even cost

Use the frozen [FullScope](FullScope2752.md) graph. Remove citations
in the indicated subtree, retain any direct client cited elsewhere,
and retain every extra seed. Count only files unreachable from all
remaining seeds. Apply the guarded sizes where known, charge direct
written roots at layout and other support at 341/467. Round once.

| Deleted citations | Exclusive files | Layout B | Central B |
|---|---:|---:|---:|
| 3 | 1490 | 31754112 | 27760606 |
| 3.2 | 753 | 28904316 | 25667207 |
| 3.2.3 | 654 | 28531573 | 25390847 |

These experiments are nested. For 3.2.3 there are seven seeds.
LargeFirstBook29 remains reachable elsewhere. FrontBound alone
accounts for 16986704 B. Another 5864916 B require removing all
of SelectionAll, TransportAll, TransportCheck and WireBounds.
SelectionAll alone loses 1559987 B. Words shares its exclusive
part with other clients. The script reports every intersection.

The direct case is aimed at replacing the **entire** recorded
supplier, including the front, selection, transport and words.
Do not add the overlapping [ranked cuts](SizeRoutes2752.md).
Against the uncut gap of 41110111 B, removing these files for free
leaves 15719264 B. Against the full ranked package, withholding all
13554137 B of ranked credits, this route wins only if the additional
consumer, retained dependencies and incremental producer fit in
11836710 B. This is a conservative threshold. It leaves unchanged
all paper allowances and global patches. The seven roots form an
accounting experiment, not a proof of live declaration reach.

First test the two k = 1, q = 29 statements above with the ordinary
source. Measure the added bytes over the 50-cell implementation.
Retain every shared helper still needed, rerun the declaration pass
and reprice the union before taking any credit.

Run [UniformHeavy2752.py](scripts/UniformHeavy2752.py) under python3 -I -B
with the FullScope directory containing new, edges, mapping and cuts.
Use StepCensus2752 at 19369bcf0 for the stage assignments.
