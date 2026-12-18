# Pricing the omitted duty transitions

The small branch has two disjoint truncations. Use the existing global 0.123 μG reserve once, as in [retained26](../src/Uniform2754OrdinaryHistoryOmitWhole.lean). Within the remaining rows, choose a detailed activation cap L. Route every history exceeding L anywhere to a second, positive calculation using the same paired mask tests. Pay an independent, much smaller surcharge for the first pruned prefix. The calculations below refer to the duty branch only. Keep the direct calculation separate.

The [pilot](Uniform2754ChainCompactWindowLedgerDueTail.cpp) tests the second calculation. Its decimal results are floating projections, conditional on the physical rank and terminal comparisons. There is no directed numerical certificate yet. We have not replaced the 114.232326 μG stored sensitivity with another booked value.

## All-load projection

The [table](Uniform2754ChainCompactWindowLedgerDueTail.csv) covers every q from 3 through 28 and all widths. All entries are additional raw μG above the detailed duty price at the **same** cap. Lower is better. The first three columns use the old direct terminal tariffs as sensitivity checks only. The last column uses the radius-four menu and the muted debit envelope.

| Detailed cap | Terminal tariff | Overflow |
|---:|---|---:|
| 6 | Historical | 625.108367 |
| 7 | Historical | 25.035203 |
| 8 | Historical | 0.698167 |
| 8 | Duty envelope | 0.806031 |

A reasonable numerical target is 1 μG for overflow and 0.000314 μG for pruning, assuming the cap-eight detailed calculation and the prerequisites below. Keep the 0.123 μG global allowance in its existing place. Add the overflow to a **recomputed** cap-eight price with adjusted terminal rates. This table does not justify adding 0.806031 to the old cap-six estimate.

## Which activations the prior reserve covers

[ArrivalCut.kept](../src/Uniform2754OrdinaryHistoryArrivalCut.lean) retains a paired transition if the count of newly non-dark shapes is strictly below 26 + 2r, where r is the number of required slots, including any incoming slot. Both labels of every required pair are new and count even when muted. [ArrivalProduct](../src/Uniform2754OrdinaryHistoryArrivalProduct.lean) gives 2r distinct names and [Choice.shape](../src/Alias29ContactsPairChoice.lean) maps a muted role to a visit for this test. The last, unpaired word retains counts below 26. Thus total count seven already creates a gap for L=6. A hypothetical four-pair row needs eight names even with zero optional names. Extending the second calculation to *all* counts through q is valid by nonnegativity, with harmless overpayment above the threshold.

Partition using the actual physical activation count before averaging the rank tests. Attach a sticky bit, set when the first count above L occurs, to the word recursion. Only bit zero at the end uses the detailed calculation. The overflow calculation initializes the bit at zero and reads only bit one at the end. Its whole prefix can be enlarged, including the steps before the overflow. No difference of two approximate calculations is necessary.

## Price for pruning light prefix states

Use [the original mixture](Uniform2754ChainRimInput.py). The weight in the binary input is already in μG by [coeff](pack_join_shallow_reconcile.py) and [weight](pack_join_gapcheck.py). It includes 10⁶, the 200-bit price bank, the position count and the unit factor. The coefficient for k live labels is that weight times choose(q,k) (u−1)^(q−k) / u^q. The four retained dates still need summing. At k=0 the root has no activation and all slots missing, which would require unavailable pairs. There is no positive branch.

Use limitedRow C **before** truncating. In the proof of [retainedWhole](../src/Uniform2754OrdinaryHistoryOmitWhole.lean) apply [omitRaw](../src/Uniform2754OrdinaryHistoryOmitRaw.lean) to limitedRow C instead of C. The left side is unchanged by idempotence. The kept recursion with this clipped cost is bounded by the full recursion with that cost because every retained-choice indicator is at most one and all physical terms are nonnegative. Hence at entrance to word w in 0…7, each remaining date costs at most 72·9^(7−w) by [exitLimit](../src/Uniform2754OrdinaryHistoryOmitExit.lean) and the rollCap argument in [omitRoll](../src/Uniform2754OrdinaryHistoryOmitRoll.lean). Apply this bound to the physical continuation the first time a state is dropped. Only on the remaining continuations relax back to C. This does not assert any bound on arbitrary enlarged signed tariffs. A majorizing forward mass is sufficient if it upper-bounds the actual mass in the dropped bucket.

For each load and width at w=0 there are q positive-root candidates. At each w=1…7 there are at most choose(q+4,4) quadruples k,x,y,z with sum ≤q. There are four possible tags for each of x,y,z and two bits each with two values (incoming and has-seen-a-duty), hence at most 256 times that many buckets. This uses DUE_ALL=1 and duties=1. At 7 all widths are merged, and retaining a factor of three still bounds the count. For an upper mass threshold ε in μG, the total surcharge is at most

    3·4·72·ε [403·9^7 + 256·237315·(1 + 9 + … + 9^6)]
    = 31384082159378208·ε μG.

At ε=10^−20 this rounds up to 0.000313841 μG. If the detailed and overflow branches are both pruned they need independent allowances. The overflow pilot uses no threshold. This argument requires an exact or upward-rounded mass comparison, so a comparison of unguarded floating masses is insufficient for a certificate.

## Common rate across the two sides

For the overflow price retain k,x,y,z, with k current, x,y exact releases one and two words back, z an upper count three words back, and k+x+y+z≤q. Keep a three-way flag recording no earlier loss, earlier loss without incoming duty, or incoming duty. Start in the first state. At word w, let d be the exact loss mask. Propagate incoming from bit 3 of d, and set the earlier-loss flag on every nonempty d. At word seven use the separate accounting described below.

Use rates in units of 1/4096. The k live labels are priced separately, x cannot activate, and each of y,z can be enlarged to the list 8,4,2,2,… truncated to its size. Before any duty use 4,2,2,… since an outer tag is then impossible. This follows from uniqueness of the marked radii two and four in each cohort and [gateLimit](../src/Uniform2754SmallDueCapacity.lean) with the larger of the two side prices. For the remaining q−k−x−y−z slots use the width-16 bound on startRate in [Tape](../src/Alias29ContactsPairTape.lean). This is 0 at w=0, 16/15 at w=1,2, 31/30 at w=3, 481/480 at w=4 and 1 afterwards. Replacing a surplus old label by an unused z position is safe because its new weight is at least 2. Define C_n as the nth elementary symmetric polynomial in this list. Since each selected owner's rate is the same on both sides after enlargement, n activations split into e early and l=n−e late with total scalar C_n choose(n,e)/4096^n. At the next word propagate

    (j, k+n−j, x, min(y,q−x−k−n)),

where j is the surviving live count. This is [fullStep](../src/Uniform2754SmallDueWindow.lean), after erasing all tags. The direct prefix up to the first nonempty d may use the same comparison as every other word. At d=0 and no incoming duty the paired transition has no mandatory roles and agrees with the ordinary transition with the exact both-side rates before enlargement.

## Forced roles and the single polynomial

For one target profile and one inclusion-exclusion superset of d, write U for the live affine polynomial in the survivor variable, V_i for the optional affine polynomial at slot i, A and B for the sums over the allowed slots of each half. Define m=(2d+incoming) mod 16, r=popcount(m). If any required slot is unavailable or n<2r the entry vanishes. The r pairs require a early and b late labels in total, a+b=2r. The cardinality identity is

    choose(n,e) (e)_a (n−e)_b = (n)_(2r) choose(n−2r,e−a).

Use falling factorials and a zero binomial for out-of-range indices. The reserved outer label contributes a silent factor and the reserved inner contributes 1+V_i by [reservedSum](../src/Alias29ContactsPairRankSeats.lean). Summing over e leaves

    C_n / 4096^n · (n)_(2r) · 4^max(0,r−1)
      · U^k · (A+B)^(n−2r) · ∏_{i∈m}(1+V_i).

Use the average of the two narrow/full profiles and the usual signed expansion of the exact mask. The factor 4^max(0,r−1) comes from the r outer contributions and one radius-four coupon whenever r>0. For the two profiles, if the unmarked sum is P and the sum excluding radius two is Q, [blend](../src/Alias29ContactsPairBlend.lean) gives Q+(P−Q)/2 for r=0 and (P+Q)/8 for r>0. The latter combines with 4^r from the outer roles. These statements occur in a physical nonnegative sum. Never take the upper of signed summands separately before cancellation. All coefficients needed here have an exact rational form. The C++ test at q=7 compares the polynomial with direct summation of every side split on 81,792 coefficients. The largest absolute difference divided by max(2^(−6n), |coefficient|) was 3.4·10^−14.

## Last two words

At word seven enumerate a nonempty exact mask d and each suffix h obtained by repeatedly erasing the least set bit while nonempty. This picks a unique first retained date, the least set bit of h. Set old=d xor h. Use m=(2 old + incoming) mod 16 in the forced-role formula and keep d itself for the exact rank mask. Include histories precisely when there has been an earlier loss or old is nonempty. A completed earlier duty contributes even if m is empty. This is the DUE_CLOSED branch. The case with neither an earlier loss nor a prior position belongs to Direct. A nonempty old never contains bit 3, so its induced m is nonempty.

Let c=k+n for word seven and v the surviving count. For word eight at most q−c labels can newly activate. Slots released at seven have age one and are unavailable. For the activation vector of length q−c use two entries 8, two entries 4, then 2, truncated. This covers both recent cohorts even when a radius-four label can start earlier, by [Clock](../src/Uniform2754SmallDueClock.lean) and [highest](../src/Uniform2754SmallDueGate.lean). Use the elementary symmetric coefficient for i entrants times the maximum, by survivor and mask, over every split into ordinary and late-only entrants. Saturate the surviving count at six using the same terminal support rule as the compact direct calculation. Accept if the incoming overflow bit or i>L.

For common tickets keep at most q−c labels and use three 8s, three 4s and 2 elsewhere. By [unitsAt](../src/Uniform2754ChainRimBuckets.lean) and poolBase≥4 only releases at 4,5,6 can require premiums. The fresh pool has at most c labels. Price every unused dark slot at 8/2048 and use the same positive overlap contraction as the coarse direct calculation. The two special singleton mask lanes are paid as well as the generic lanes in this coarse calculation, which can overstate the price.

Use the radius-four fresh menu from [menu](Uniform2754ChainRimPrice.py). For r forced pairs in word seven, the number μ of muted labels lies in [r,2r]. Each outer is muted. Each inner may also be muted. For a date t within that word, [withheld](../src/Uniform2754OrdinaryHistoryBudget.lean) is c(2^(t+1)−2)+μ·2^(t+1), and [laterDue](../src/Uniform2754OrdinaryHistoryMutedLater.lean) reduces the available invoice by the same extra μ·2^(t+1). Evaluate the first and every later early menu at each μ, then take the coefficientwise maximum of the assembled early polynomials within this r. Clamping the requested capacity below zero to zero agrees with natural subtraction. A larger μ does not automatically give coefficientwise dominance of the policy output. The late menu depends on radius and its own live limit. [Cell.bill](../src/Uniform2754ChainRimCells.lean) and [PackedRow.run](../src/Uniform2754ChainRimRun.lean) give the interface. Because menus contract against nonnegative weights, the coefficientwise maxima are safe.

For the detailed retained calculation one can instead refine the muted count by replacing 1+V_i with z+V_i in the forced inner product, assigning the coefficient of z^a to μ=r+a. Keep tag 3 for radius four without two via narrowEq. For legality in FullFits erase tag 3 to 2. Obtaining the cheaper code-3 price needs a strengthened coveredBy assertion explicitly excluding a second premium in that cohort. This last refinement is unnecessary for the overflow branch.

## Replay and proof obligations

Run the following in this directory, with policy and coefficient overrides unset. A negative limit includes every branch. Limit zero runs the independent side-split comparison at q=7.

```sh
d=$(mktemp -d)
p=Uniform2754ChainCompactWindowLedgerDueTail
python3 -B Uniform2754SmallDueInput.py "$d/input"
python3 -B "$p.py" > "$d/four"
python3 -B "$p.py" --check
clang++ -std=c++20 -O3 "$p.cpp" -o "$d/tail"
"$d/tail" 7 0 "$d/input"
for l in 6 7 8
do
  for q in $(seq 3 28)
  do
    "$d/tail" "$q" "$l" "$d/input" || exit 1
  done > "$d/$l"
done
for q in $(seq 3 28)
do
  "$d/tail" "$q" 8 "$d/input" "$d/four" || exit 1
done > "$d/adj"
python3 -B "$p.py" "$d"
```

The [input checker](Uniform2754ChainCompactWindowLedgerDueTail.py) verifies the falling-factorial identity on 3,915 tuples and the threshold constant with integers. The calculation still needs exact menu transmission for the given policy, a directed replay of all signed profile coefficients, positive majorants for rows after mask subtraction, and the link from physical first loss to the flagged recursion. In particular the activation error cannot be inferred by extrapolating a few observed differences. The role count support and the coefficients in this note only price overflow. Using the same envelope everywhere is too expensive. At q=20 the full coarse duty estimate alone is about 350,611 μG, including about 16,035 μG at r≥1.

The optional command below prices all rows with at least three forced pairs at word seven. The q=20 and q=28 results were respectively 0.230274 and 0.448932 μG. To charge these in full, restrict the overflow calculation to r<3 or take a deliberate overlap allowance. The detailed calculation then needs only zero, one and two forced pairs.

```sh
TAIL_MIN_PAIRS=3 "$d/tail" 20 -1 "$d/input" "$d/four"
```
