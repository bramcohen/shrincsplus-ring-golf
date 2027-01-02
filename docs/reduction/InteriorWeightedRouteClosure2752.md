# Direct weighted Interior bound and the import cut it can earn

The direct route replaces the live numerical input to L.3.ASM. Its
first useful target is the tight cap `totalCost exactRows ≤ 4271/2`.
Replacing only the live premise has little size effect if the new
consumer still imports `InteriorPairAll75` for the price. Keeping the
physical source proof also retains old tick tables through a separate
import path. The larger cut requires moving the legacy endpoint
lemmas out of that path.

## Live interface

For each `k : Fin 3`, `4 ≤ q ≤ 28`, and `c ∈ cases selected k q`,
write `M(k,q,c)` for `avg (fun a => avg (caseMass k q lo hi c a))`.
Use the following input to a separate `livePair` module.

```text
(∃ a r, caseMass k q lo hi c a ≠ 0) →
  M(k,q,c) ≤ handoff * kernelCost f k q c
```

The checked coordinate is `(k,q,c,previous k q c)`. In particular,
`previous` uses the very same selected menu as case membership. The
value at another predecessor gives no bound at this coordinate. The
case proof may choose a different physical menu for each live case.
Use `caseCover` pointwise for the hit event and `casePositive` on its
complement. Average twice and sum over selected cases. For a dead
case the left side is zero and `kernelCost` is nonnegative because
the numerator is natural. Multiply by nonnegative `W k q` and use
`pairY` to combine the bounds. This is the existing proof of
`livePair` with the source lookup replaced by the displayed inequality.

The old premise implies the new one by `caseBound` followed by
`SourceCheck.bound`. To retire the old producer, derive the inequality
from the actual varying source through `Checked.exact_bound`. Split the
physical fields out of `SourceCheck`, retaining `EntryFit`, `MixFit`,
`PhysicalDate`, the first-date scale, and the actual slices at the same
coordinates. With `D = (16 * 2^k)^q * 2^200`, the physical comparison
bounds `M` by `(257/256) * p.exactValue / D`. For a replacement checked
integer numerator `N` at positive scale `S`, require

```text
p.exactValue ≤ N / S
N ≤ S * f k q c (previous k q c)
```

These are sufficient by nonnegative multiplication and positive
division. Exact common-scale replay is one way to prove the first
inequality. A one-sided transition certificate works too, with the
same boundary values, local keys, maxima, and directions at every
step. It can skip a split only if the new common state dominates each
physical successor. In particular, two branches of weights `(1,0)`
and `(0,1)` have sum of local maxima `2`, while the maximum after
summing the two columns is `1`. That interchange would underpay.
[Exact scaled checker](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5cacb5b638c4936a13258e01957b65c29654d490/docs/reduction/InteriorExactScaledChecker2752.md)

A useful closed provider supplies both the live inequalities on the
physical cases and the checked weighted sum for its own `f`. Simply
accepting an arbitrary `f` with both proofs as a new final certificate
premise leaves L.3.ASM open. The compatibility adapter from
`SourceCheck` belongs with the old provider so its import will not
continue to retain that producer.

## Weighted aggregation and cap

For a kernel encoded with the existing denominator, `liveJoint`
uses `257 * exactSum f ≤ 572283269120` and `exactTotal`. The sum covers
exactly 75 pairs: three widths, 25 loads. The local mass comparisons
are on the selected cases. The unchanged spill is 3,752,528 ticks.
Equivalently the new ledger can directly check the sum of paid case
amounts against 2,235,481,520 ticks and use `joint_of_rows`. This gives
2,239,234,048 ticks, the existing tight cap. The exact closed
`cs75` ceiling supplies an independent reference: its sum is
2,220,768,243 before the handoff. The paid reference is
`570737438451 / 256`, which is about 6,038,401 ticks below the tight
case allowance. That is a reference margin. The cost of the new local
transition upper bounds still has to be proved.

Per-case ceilings can be taken after multiplying by `W` and `257/256`.
A source census of `selected` finds 9,704 cases over all 75 pairs,
including dead cases, with 4,187, 3,394, and 2,123 by width. This
rounding adds fewer than 9,704 ticks, or 0.009255 μG. The available
margin pays that rounding if the new unrounded ledger stays within
the old reference. Proving the tight checker gives zero change to the
joint cap and preserves the low/Late allocation that uses it. The
loose-only alternative allows 2,526,828,315 case ticks, but releases
291,346,795 more ticks, or 277.85 μG, than the tight cap. It cannot
also supply the current tight bound to low/Late.

## Retained dependencies

The source census below simulates import cuts at both the bundle pin
`5e5a8d2f5` and Cedar’s comparison pin `696ed294df50`, rooted at
`Uniform2752CertificateWithWalk`. The four cuts give the same counts
and raw bytes on both pins. The model
keeps the certificate setup, reader/low, price, segments, and walk
imports. It treats replacement sources as empty and measures old Git
blobs only. At the physical seam the replacement additionally retains
`InteriorParamSource`, `InteriorParamPlace`, `InteriorParamComplete`,
`InteriorParamPayment`, `InteriorParamOffset`, `InteriorBandPlan`,
`InteriorBandPartition`, and `InteriorFoldSpill` (all with the
`Uniform2752` prefix). The inputs are conservatively rooted before
declaration-level pruning. To reproduce, walk ordinary header imports
using `git ls-tree`, `git cat-file` and `tools/build.py:header_imports`.
Substitute the listed imports for the `CertificateReduced → CertificateJoint`
edge. For the band split, replace `BandSchedule → BandTicks` with
`BandRoute`, `BandPlan`, and `InteriorFoldTickDefs`. Subtract the new
closure from the old one and sum the pinned blob sizes. Keep the other
imports unchanged in the comparison to isolate the effect.

| Overlay | Exclusive old modules | Raw old bytes |
|---|---:|---:|
| Remove only `CertificateJoint → InteriorPairAll75` | 48 | 261,616 |
| New numerical provider and the actual physical source seam | 79 | 409,183 |
| Same physical seam with the legacy band endpoint split | 105 | 1,225,550 |
| Whole Joint edge, before restoring physical source imports | 274 | 1,894,622 |

The 79-module result comprises 139,399 B of InteriorPair, 223,328 B of
InteriorJoint, 17,279 B of InteriorBand, 6,507 B of InteriorParam, and
22,670 B of other modules. It includes all 25 `InteriorPairAll75_q*`
shards, `InteriorPairFastEval2752`, `InteriorPairBridge2752`,
`InteriorJointLedgerBuild`, and `InteriorJointStrictTerminal`. Keeping
`exactSum_fastJointKernel_price` keeps those providers reachable. The
retained physical chain starts at `InteriorParamSource`, passes through
`InteriorParamMargin`, `InteriorHistoryCertificate`, `InteriorHistoryTrace`,
and `InteriorJointSchedule`, and reaches `InteriorBandSchedule`.
That module imports `InteriorBandTicks` and all 25 dated tick shards.
The `InteriorUnlink2752` split moves the old closing lemmas to optional
modules while keeping `PathsAt`, `Kernel`, `previous`, and `kernelCost`
where the physical path needs them. With the direct live consumer the
split exposes 816,367 additional raw bytes in these same 26 modules.
The retained physical tariff/sieve dependencies still reach
`InteriorBandSieve`; the RS-22 provider cut is a separate change.

## Replacement size and pilot acceptance

The route table’s 0.15–0.35 MB packed allowance is a planning range.
One explicit data layout stores final ceilings in ticks, with at most
one 32-bit slot per selected case. The nonnegative ceiling table can
fit this width whenever its checked sum fits the tight cap, which is
below `2^32`. The 9,704 slots take 38,816 binary bytes, or 77,632 ASCII
hex digits before wrappers. There are 75 pair lengths and at most
241 slots in one pair, so emit pair-sized literals and keep the
coordinate order implicit in `cases selected`. The 75 pair ceilings
alone need only 300 binary bytes. These numbers price the final ledger,
whose stored entries still require proofs against the transition
checker. The transition directory and the Lean proof of its physical
inputs are the unmeasured remainder. A literal dump of all
intermediate numerators and scales is a different, larger design.

Cedar measured 1,582,518 R4 B for the whole Joint edge. If its
observed raw-to-R4 ratio also applies to the two smaller cuts, and if
RT-14’s `47,633,289 / 59,442,634` packed-to-R4 ratio applies, gross
packed savings would be about 0.274 MB with the physical seam alone
or 0.820 MB with the band split. Subtracting the 0.15–0.35 MB
allowance gives −0.076 to +0.124 MB and +0.470 to +0.670 MB,
respectively. This calculation is a sensitivity case, since the
removed modules may pack at a different ratio. The full-edge figure
would become available only if the new proof also replaced the
remaining physical dependencies. Count no incremental packed saving
until the paired checker uses the same certificate root and closes
the physical and arithmetic premises. Do not add the separate
612,610 R4 B sieve-provider figure to either modeled cut.
[Matched RT-14 size stages](https://github.com/bramcohen/shrincsplus-ring-golf/blob/6d219588433e0bd76d7fc3363d2e25c82c8875d9/docs/reduction/SizeCombined2752.md)
[Joint and sieve inventory](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296032075)
[Consolidated route table](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296159457)

A small pilot at `(k,q) = (0,4)` covers 50 selected cases. The
`(0,21)` control covers 241, the largest selected-case count. Keep
`caseMass`, the first-date payment, and the per-pair paid totals on
both. Report the number of distinct transition rows, the maximum
bit widths of the numerator and scale, kernel time and memory, and
paired retention. The count of output cases gives no bound on the
number of internal transitions. These pilots still need actual
physical inputs and a checked aggregate. The present paper proves
the interface and measures the simulated source cuts.
