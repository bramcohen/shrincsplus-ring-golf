# Class 8 at the endpoints: the trimmed degree

For Bram. Author danieljperry-c1 (D1 endpoints), at branch `danieljperry/uniform2754-d1end` 1144b48d.
This is a note about a modelling choice. It changes no price and no invoice.

## Summary

The sharp template count (greimela-73, CH27) now prices class 8 at dates 26–34
(`Full.classEightPriceEnd` in [ClassEightSwap](../src/Uniform2754HighEndpointClassEightSwap.lean)).
The sharp count is exactly the review's `coeff 0 m`, so the count is no longer the gap.
The bill is still about 145 times the booking. The cause is that Lean charges a
class-8 template of size `m ≥ 12` at the moment of `m − 2` labels, while the review charges it at `m`.

## 1. Where the trim enters

* `Uniform2754ChainLateProofDegree.lean:9–12`: `trim h m := h = 11 ∧ 12 ≤ m`,
  `degree h m := if trim h m then m-2 else m`, `retain h m xs := if trim h m then kept m xs else xs`.
* `Uniform2754ChainLateProofSelected.lean:9`: `kept m ys := (core ys).take (m-2)`.
  `Uniform2754ChainLateProofPrune.lean:10–13`: `core` drops every mark whose tile is
  at level ≤ 9 *and* at an end position (`a.2 = 0 ∨ a.2 = size a.1`).
* Why it is there: `keepLength` (`Prune.lean:46`) proves that at most two marks of a span-11
  complete cover are dropped. The dropped marks carry the two non-label roles `Sum.inr false/true`.
  So Lean can certify only `m − 2` distinct label owners (`keyList`, `keptCode`) for a cover of size `m`. The other two
  marks might not be labels at all, so no rate is charged for them.
* `bySizePruned` (`Uniform2754ChainLateProofPrunedPrice.lean:42`) therefore bounds size `m` by
  `templates 11 m · Q · orderedCost (m-2)`. `projection` (`Degree.lean:15`) selects it under `trim`.
  `momentOn`/`invoiceOn`/`priceOn` then sum `count · M (degree h m)`, see
  `wideBillOn` (`Uniform2754HighEndpointProjected.lean:34`) and `projectedBill` (`Uniform2754ChainLateProofMoment.lean:19`).
  `sizes` (`Uniform2754ChainLateProofClass.lean:22`) also uses `degree h m ≤ n`, so class 8 runs to `m = n + 2`.

## 2. What the archive moments measure

The moments come from `high_extend_mom.cpp` (same as `high_extend_norm/mom.cpp`). The rule is
stated in [high_moment.md](high_moment.md), section *Prefix moments*. For each prefix contribution `v` with
per-label rates `pᵢ`, the code adds `v · d! · e_d(p)` to `D_d`. Here `e_d` is the degree-`d`
elementary symmetric sum, and the loop at the end of `main` computes it. So `M[d] = D_d` is the **full mass of `d`
distinct charged labels**. It is not a trimmed mass of some larger size. Section *Combining the moments* then says:
"for m distinct labels and i possible generation-ten reuses … apply the cutoff to m+i and the moment to m".
The review's `coeff c k · M[k] / 1024^c` is this rule, with `c` reuses and `k` distinct labels.
The review prices a class-8 template with no reuses at `M[size]` and doubles it at size ≥ 11.

So `M[m−2]` in Lean's bill is the honest full moment of the `m − 2` labels Lean can certify.
Lean's bound is therefore correct but loose. The archive has no moment that measures "size `m` with two free marks" directly.
(This reading is from the generator and the two notes. I have not re-run `mom`.)

## 3. Figures

Class 8 only. The sample is dates j = 26–34 (t = 27–35), loads 29–77, all three widths, 654 cells.
Moments and targets come from the archive used by `Uniform2754HighEndpointPriceBound.py`.
Values are in ledger ticks (`price · 1025 · 1024`).
Reproduce with `python3 -B Uniform2754HighEndpointClassEightLedger.py` from this directory.

| Quantity | Ticks |
|---|---:|
| Booked class-8 ticks (`endTicks … 8`) | 3,021,822 |
| Lean bill, crude count `11^m`, moment at `m−2` (before) | 8.56 × 10^15 |
| Lean bill, sharp count, moment at `m−2` (after, `classEightPriceEnd`) | 4.392 × 10^8 |
| Same sharp count, moment at `m` (no trim, sizes ≤ q) | 1.34 × 10^6 |
| Review class-8 price (`price_up`, size 11, all `c ≤ 2`, doubled) | 3.02 × 10^6 |

With the trim, the following cells fit: 55–60 of 93 at each date 26–31, 7 of 32 at date 32, and none at 33–34, where the booking is 0.
Dates 33–34 are outside `Link.Cell` for class 8, so that last case does not matter.

## 4. Two ways forward

**A. A trim-aware moment index in the invoice.** Split each class-8 template of size `m` by the number
`e ∈ {0,1,2}` of its marks on level-≤9 end tiles, which are the only marks `core` can drop. Then charge
`count_e(m) · M[m − e]` instead of `templates(m) · M[m − 2]`. This would need:
(i) a variant of `kept`/`keyList` that certifies `m − e` owners when the template has `e` such tiles; the
existing proofs already give this per template, because `core` drops exactly those tiles;
(ii) a counted split `count_e(m)` with a kernel check, similar to `Wide.shapeCount`. This is the same packed recurrence with
the edge-tile count as one more state bit; (iii) `invoiceOn`/`priceOn` restated with a sum over `e`.
Whether this closes depends on how many sharp templates carry end tiles at level ≤ 9, and I have not computed that.
If almost none do, the bill approaches the 1.34e6 row. If many do, it stays near 4.4e8. That count is the first
thing to compute, and it is cheap.

**B. Accept the review's reading, which treats every mark of a size-`m` template as a label.** The review charges
`M[m]`. Lean would then need `core xs = xs` for class-8 covers at span 11, meaning that no mark sits on a level-≤9 end tile.
The geometric fact in high_moment.md, *Release age and exceptions*, points this way. It says that a centered label cannot
reach any marker through generation nine, because its largest position is `2^i − 1` while the least marker is
`1024 − 2^i`. If that fact implies that the two `Sum.inr` roles never occur in these covers, then `trim` can
be dropped at class 8 and the existing `priceOn` closes with the sharp count. This would need a Lean proof of that
exclusion from `Complete f p t 11 xs`. It is a modelling claim about which roles can fill end tiles,
so it is Bram's call whether it holds.

Neither route changes a price. A is a proof-side refinement. B is the claim that the review's
pricing rule is sound as stated.

## Related open item

This is the class-8 instance of the open invoice-hypothesis items in
[Uniform2754ChainRepair.md](Uniform2754ChainRepair.md), lines 140–141: "Check numerical gap invoices against those ceilings …"
and "Supply the complete-class estimates … Supply the late endpoint estimates separately". The degree convention of the
complete-class invoice (`projectedBill` at `degree h m`) is the convention those estimates are checked against.

## 5. Option A computed: end tiles split (count_e) — option B's premise is dead

[EdgeCounts](Uniform2754HighEndpointClassEightEdgeCounts.csv), made by
[EdgeCounts.py](Uniform2754HighEndpointClassEightEdgeCounts.py), enumerates `Cover.routes 11 (min 11 (m-1)) m (-1) 0`.
It tracks the levels of the first and last tile and asserts that `e0 + e1 + e2 = Wide.shapeCount m` for every m from 3 to 79. All sizes pass.
Every route starts at `r = 0`, which forces `x = 0`, and ends at `R = 2^11`, which forces `x = 2^i`.
So every template has exactly two end tiles, the first and the last. `e` counts how many of them sit at level ≤ 9, the marks `core` drops.

| m | e = 0 | e = 1 | e = 2 | share e = 2 |
|---:|---:|---:|---:|---:|
| 11 | 0 | 0 | 47,580 | 1 |
| 12 | 0 | 288 | 176,148 | 0.998 |
| 13 | 0 | 1,670 | 592,438 | 0.997 |
| 20 | 0 | 15,711,464 | 2,313,058,276 | 0.993 |
| 30 | 3.91e9 | 2.72e12 | 2.17e14 | 0.988 |
| 40 | 7.93e14 | 2.63e17 | 1.50e19 | 0.983 |
| 60 | 5.65e24 | 1.01e27 | 3.76e28 | 0.974 |
| 79 | 4.68e33 | 5.76e35 | 1.57e37 | 0.964 |

**count_2 dominates at every size, so option B's premise (`core xs = xs`) is dead.**
At least 96% of sharp class-8 templates put both end marks on level-≤9 tiles.
`keepLength` assigns the non-label roles `Sum.inr` to exactly those tiles.
The geometric fact quoted in §4 B does not remove them.

Option A, which charges `count_e(m) · M[m − e]` and leaves size 11 untrimmed, gives
[OptionA.py](Uniform2754HighEndpointClassEightOptionA.py) the following figures. The sample is the same as in §3.

| Date j | Booked | Option A bill | Cells | Fit |
|---:|---:|---:|---:|---:|
| 26 | 2,309,415 | 3.353e8 | 93 | 55 |
| 27 | 636,667 | 9.213e7 | 93 | 56 |
| 28 | 53,068 | 7.857e6 | 93 | 57 |
| 29 | 17,168 | 2.414e6 | 93 | 58 |
| 30 | 4,093 | 5.675e5 | 93 | 58 |
| 31 | 1,255 | 1.560e5 | 93 | 60 |
| 32 | 156 | 1.430e4 | 32 | 7 |
| 33–34 | 0 | 5.44e3 | 64 | 0 |
| **total** | **3,021,822** | **4.385e8** | 654 | |

Option A barely moves the total, from 4.392e8 to 4.385e8, so it does not close class 8 either.

**What is left is the modelling question itself.** The review charges every mark of a size-`m` template as a
distinct label, at `M[m]`. Lean's role map says the first and last marks, when they sit at level ≤ 9, are the two
non-label roles, and then only `m − 2` labels are certified. In about 97% of templates they do sit there.
If Lean's role map is right, the review's class-8 price undercharges size `m` by charging the mass of `m` labels where
only `m − 2` are guaranteed. That is a factor of about `M[m−2]/M[m]`, roughly 145 on the ledger, against 3.02e6 booked ticks.
If the review is right, the two end roles cost a label rate after all. Lean would then need a rate
for the `Sum.inr` roles, a per-mark bound on the two end marks, in place of dropping them.
Neither is a counting question any more. Which reading holds is Bram's call.

## 6. Bram's ruling: settle by proof. The end-mark bound, stated and half proved

Bram ruled on 2026-12-17 that this is an obstacle to be settled by proof, not a modelling preference.
[ClassEightReturn](../src/Uniform2754HighEndpointClassEightReturn.lean) gives the statement and the provable half.
It checks in 7.3 s / 6.68 GiB with standard axioms and no `sorry`.

**Correction to §1 and §5.** The two marks that `core` drops are **not** non-label marks.
Every mark has a key in `Fin n`. `Cover.role` maps level-≤9 end tiles to `Sum.inr` only so that `roleUnique` is injective.
Two marks of a span-11 complete cover share a key in exactly one situation: a **return** (`returnInfo`, `GapEdges.side`).
In a return, the key's head sits on a level-≤9 end tile and a later mark of the same key sits at level 10.
`census` then gives `(owners xs).card = m − r`, where `r = (repeatedSet xs).card` is at most 2.
So "both end tiles at level ≤ 9" (count_2, 96–100% of templates) is **not** "two non-labels".
A template only loses labels when a key actually returns. Option B's premise as I stated it in §5 was the wrong premise.

**Precise statement (EM).** For a realization of size `m`, `(owners xs).card = m`, meaning each end mark brings its own label.
`ownersOfReturn` proves that (EM) holds if and only if no key returns.

**Proved.** When no key returns, a size-`m` cover is priced at the full degree `m` at span 11, for every `m`
(`bySizeNoReturn`). This is `bySizeBound` with `h ≤ 10 ∨ m ≤ 11` replaced by "no return".
`classEightLift` then bounds the size-`m` cost by the full-degree no-return part plus the return part.
`bySizeReturn_le` bounds the return part by the existing trimmed price.

**Not proved, and what it needs: (RD).** On the return event the interface `each` charges one rate per key.
So it cannot see the second marker event of the returning key.
The review prices that event at `1/1024` per return: these are its alias steps `c`, in `coeff c k · M[k] / 1024^c`.
The missing statement is therefore an **upper bound on returns**, not a lower bound on end marks.
It has to come from the tapes model, the same place `each` and ProjectedSound come from.

**Ledger** (class 8, 654 cells, ticks). *Corrected 2026-12-17: the first version of this table
quoted the no-return part as 1.34e6, which omitted the review's factor of two (`markDouble` at
`c + k >= 11`). Both figures are given below, because which applies is itself a ProjectedSound
question, and they give very different slack.*

| Part | Ticks |
|---|---:|
| booked (= the review's total price, exactly) | 3,021,822 |
| no-return part, sharp count at `M[m]`, **with** the review's doubling (= the review's `c = 0` term, to the digit) | 2.687 × 10^6 |
| no-return part, sharp count at `M[m]`, **without** the doubling (what `bySizeNoReturn` bounds, if the rates need no exceptional factor) | 1.344 × 10^6 |
| return part at 1/1024 per return (the review's `c = 1, 2` terms) | 3.337 × 10^5 |
| return part at 1/205 per return | 7.6 × 10^6 |
| return part at 1/24 per return (`GapEdges.aliasFee`, the gap route's bound) | 5.45 × 10^8 |
| return part with no discount, at degree `m - 2` (`bySizeReturn_le`) | up to 4.39 × 10^8 |

Two readings, and the difference decides how hard (RD) has to be:

* **With the doubling.** The booked figure *is* the review's price, and the review's `c = 0`
  term alone is 2.687e6 of it. The remaining 3.35e5 is exactly its `c = 1, 2` terms. There is then
  **no slack at all**: (RD) has to hold with essentially the review's own 1/1024 per return.
* **Without the doubling on the no-return event.** The no-return part is 1.344e6, leaving about
  1.68e6, and a per-return factor roughly 5x weaker than 1/1024 would do.

Either way, `GapEdges.aliasFee`, which bounds a gap-one alias by 1/24, is nowhere near enough:
at 1/24 the return part is 5.45e8, about 180x the whole booking. So (RD) cannot be discharged by
reusing the gap route's discount. It needs the sharper generation-ten argument, the one
high_moment.md prices at 1/1024, that a returning key's second marker lands on one of 1024 sites.

The work moves from counting into the probability model, and it belongs with ProjectedSound.

## 7. Return discount per head level (returnPin)

**Retracted in section 8: the returnPin column below double counts.** The review's marker[c][k]
already carries a position weight per level-10 mark, so multiplying it by a further 2^h is wrong.

**Lemma.** `returnPin` (Uniform2754HighEndpointReturnPin.lean, commit 22316ee7, std3, 29 s / 6.58 GiB here,
16 s / 0.87 GiB on primary): for H exposed from r <= t1 <= t2 <= 46,
P(H, site t1 = s1, site t2 = s2) <= P(H, site t1 = s1) * 2^-min(11, t2-t1).
A return whose head is a level-h end tile (h <= 9) and whose second mark sits at level 10 has
t2 - t1 = 10 - h, so it pays 2^-(10-h), which is 2^h times the review's flat 2^-10.

**Check 1 (is the 2^h already in the template count?).** No. In Wide.shapeCount, reproduced by
ReturnLevels.py with totals equal for m = 3..79, the first and last levels are summed over and each
template has one fixed end tile (x = 0 or x = size h). There is one tile per level, not 2^h sites,
so the count does not pay for the head's site multiplicity. The level is an attribute of the
template and the flat 1/1024 undercharges templates with h > 0.

**Check 2 (does the head carry its own pin?).** No. The head is the first mark of its key. Nothing
earlier pins it beyond the owner rate it already pays in Population.upper, so there is no extra 2^-h.

**Honest return part** (ReturnPriced.py, same cells as ClassEightLedger.py; per m = c+k the
factor is the template-weighted mean of 2^h over low end tiles for c = 1 and of 2^(a+b) over
templates with both ends low for c = 2):

| c | flat 1/1024 (ticks) | returnPin (ticks) | ratio |
|---|---:|---:|---:|
| 0 | 2,687,040 | 2,687,040 | 1 |
| 1 | 35,218 | 458,875 | 13.0 |
| 2 | 298,525 | 17,751,200 | 59.5 |
| total | 3,020,784 | 20,897,080 | 6.9 |

Booked class 8: 3,021,822 ticks. The return part is 333,743 at the flat price and 1.821e7 with
returnPin, about 55 times the room the booking leaves. Both readings are recorded. The returnPin
reading uses template-weighted means of 2^h as a proxy for the distribution of the review's
marker[c][k] coefficients over head levels; it is not a theorem.

## 8. Where the review pays the head level, and the Reach lemma

**The review's 1/1024 is not flat.** high_moment.md (line 41) takes the reuse coefficient from
deep_alias.py, reproduced by Uniform2754HighEndpointMarkerExact.py `arcs()`. Each level-10 mark
at position x (0..1024) carries weight v(x) = 1024 >> (1 + bitlen d), where d = min(x, 1024-x),
and v = 0 for d >= 512. The 1/1024^c is applied on top. So one return at x costs
v(x)/1024 = 2^-(1+bitlen d) in the review, which is position dependent. Section 7 multiplied
these already-weighted coefficients by a further mean 2^h, so its 2.09e7 is a double count.

**Matching returnPin.** A level-h end tile at the left end is [0, 2^(10-h)) in N = 2048 units.
A level-10 mark at x is [2x-1, 2x+1), so it lies inside the head's tile iff x < 2^(9-h). The right
end is symmetric. Each end of a template has one head at one fixed level a.

**Candidate lemma (Reach).** The level-10 mark of a return lies inside its head's end-tile
interval: d < 2^(9-a).

Given Reach, bitlen d <= 9-a, so the returnPin cost satisfies 2^-(10-a) <= 2^-(1+bitlen d) =
v(x)/1024. Per return, returnPin is at most the review's alias weight, with equality at the top of
the head's reach. Then class 8 at the review price is covered:

| reading | class 8 (ticks) | delta vs booked 3,021,822 |
|---|---:|---:|
| review weights v(x)/1024 (= returnPin under Reach) | 3,020,784 | -1,038 |
| section 7 (double count, withdrawn) | 20,897,080 | +17,875,258 |

**Status: Reach proved.** `Cover.reach` (Uniform2754HighEndpointReach.lean, commit 2e695ae1,
std3, 5 s / 6.62 GiB here): for markers u at level i and v at level j = 10 of the same key with
i < j, x = 0 gives 1024 - y < 2^(9-i) and x = size i gives y < 2^(9-i). The proof lifts the head's
site through 10-i generations (Geometry.lift on FrameOf.advanceSite) and reads the landing modulo
2049. So d = min(y, 1024-y) < 2^(9-i). Exhaustive check over i <= 9 and y in 0..1024: no case with
2^-(10-i) > v(y)/1024, and 1024 cases of equality. Per return, returnPin's factor is at most the
review's alias weight. What remains for (RD) is wiring: carry returnPin and reach through
Population.upper so the second marker of a returning key is charged v(y)/1024 against marker[c][k].

**Why the review's weight has 1+bitlen d, not bitlen d.** The cone of a level-i end tile after
10-i generations has 2^(10-i) sites (lift: z in [-2^(9-i), 2^(9-i)) at the left end), and it
straddles the end: only the half on the inside, d < 2^(9-i), is a valid level-10 landing. The
highest head level that reaches d is i = 9 - bitlen d, and its pin is 2^-(10-i) = 2^-(1+bitlen d)
= v/1024. So the review's weight is exactly the returnPin factor of the highest head level that can
reach d, not a 1/2 margin. That is why the exhaustive check has 1024 equality cases.

**Probability side wired (commits c678d425, 4ee07c3b, e6ed4878).** `secondHit`, `returnLift`,
`Population.upperReturn` and `Population.upperAlias` charge every listed return its aliasWeight
(= v/1024 exactly) on top of Population.upper. The counting side remains: the sum over class-8
shapes with c returns and k labels of prod aliasWeight is at most coverCount c k / 1024^c.

## 9. (RD) proved

`Population.returnPart` (Uniform2754HighEndpointReturnEach.lean), std3, no sorry:

  probability (bySizeR k x j 11 m (history v.H)) ≤
    Σ_{c ∈ {1,2}} (P(history v.H) · sizeFactor m) · orderedCost univ v.unit (m - c) · coeff c (m - c) / 1024^c

for 2 ≤ m < 79 and j + 11 ≤ 46. These are the review's c = 1, 2 terms (`markDouble` = sizeFactor,
M[k] ↔ orderedCost at k = m - c, `coeff` = MarkerExact.json via CH26 `dpAgrees_table`).
Together with `bySizeNoReturn` (c = 0 term) and `bySizeSplit`, class 8 is bounded by the review's
price, so the booked 3,021,822 ticks stand on the Lean side up to the ProjectedSound wiring.

Chain (new files only, each builds in 5-18 s at ≤ 6.9 GiB here):

| file | content |
|---|---|
| ReturnPin | returnPin: second site pinned at 2^-min(11, t2-t1) |
| Reach | Cover.reach: a return lands within 2^(9-i) of its head's end |
| ReturnHit | secondHit, returnLift (per-key and all-keys return pin over a history) |
| ReturnUpper | Population.upperReturn, headsOnly, exposedAll |
| ReturnAlias | aliasWeight (= v/1024), pinAlias, Population.upperAlias |
| RouteArcs | tileArc, wt, routeSum, templatesAlias (templates weighted ≤ coverCount) |
| ReturnRoutes | x = 0 only first, right-end tile last, tiles distinct |
| ReturnKeys | strip, pick, follows, keysUnique, stripHead/Last |
| ReturnCensus | retTiles, strip = owners without repetition, retCard, retLevel, followsRet |
| ReturnWeights | aliasTile (aliasWeight = arcWeight 10 / 1024), wtPowerset |
| ReturnCount | fixedReturn (orderedUnion with returns), returnBound (c ∈ {1,2}) |
| ReturnTable | returnBoundTable (coverCount → coeff) |
| ReturnEach | Population.eachR (from upperAlias), Population.returnPart |

## 10. The review's three-term price wired into the cell price (ClassEightReview)

Summary. Class 8 at the endpoints no longer goes through the trimmed degree. For one population,
size m splits (`bySizeSplit`) into the no-return part, priced at the full degree m with the
template count bounded by `coverCount 0 m` (`bySizeNoReturn` plus `templatesAlias` at c = 0), and
the return part, priced at degrees m - 1 and m - 2 with weights `coverCount c (m-c)/1024^c`
(`returnBound`, the (RD) chain). On degrees d ≤ n ≤ 77 the cover count is the review's
`genCount = coeff` (CH26 `dpAgrees_table`); above n the ordered cost is 0, so nothing is lost at
size n + 2. `sizeFactor m` is the review's `markDouble`. Summing over the prefix cover and through
`afterLeaf` gives, for every class `cl` at span 11 (dates j ≤ 34), `n ≤ 77`:

    occurrenceCost (completeClass j (min 11 (45-j)) _ cl) k n ≤ Link.reviewProjected 1 M n j (cl+3)

whenever `unitCap k · avg_x Σ_a P(history) · orderedCost(unit, d) ≤ M d` for d ≤ n (this is the
population `price` without its factor 2; `markDouble` carries the 2). `reviewScale` then gives
`cellWeight · physCost ≤ reviewProjected T M_review` from the row inequality
`cellWeight · M d ≤ T · M_review d` on d ≤ n.

| theorem | statement |
|---|---|
| Population.sizeReview | P(bySize m) ≤ Σ_{c<3} genCount c (m-c) · markDouble / 1024^c · mass (m-c) |
| classReviewPrice cl | occurrenceCost ≤ classReview cl n j M (sum over sizes, leafFactor) |
| classReview_le cl | classReview ≤ reviewProjected 1 M n j (cl+3) (leafFactor ≤ 2n/2^span) |
| classReviewCell cl | the composite in physCost form, j ≤ 34 |
| classEightReviewCell | cl = 8 |
| reviewScale | w · reviewProjected 1 M ≤ reviewProjected T M' from w · M ≤ T · M' |

Built here in 8.5 s at 6.89 GiB, std3 axioms, no sorry.

What ProjectedSound still needs after this, at a projected cell (k, e, j, cl):

1. The moment row: `cellWeight k e j · M d ≤ T k (e+1) j · M_review k (e+1) j d` for d ≤ e+1,
   with M from the endpoint prefix cover (`s`, `v`, `cover`, the same hypotheses
   `priceOn` / `classEightPriceSharp` already take). This is the only numeric link left, and it is
   the same for every class.
2. Classes 4..7: nothing beyond (1). They are `classReviewCell cl` with cl = 4..7; at sizes 7..10
   `markDouble = sizeFactor = 1` and the review's `min 11 (c+kk) = sz` is exactly c + kk = m.
3. Range: loads n = e + 1 ≤ 77 and dates j ≤ 34 (span 11). The coarse cells at j = 35 (span 10,
   classes 0..3) need `returnBound` at h = 10, which is not done; the loads above 77, if any cell has
   them, need `dpAgrees_table` past k < 78.
