# Following one selected outer at the aligned cut

Row 10, j=27, width 16, scale 1/2. Use [Slots](ThreeGridSlots.md) including the proposed single-site far and middle prices, [Near credit](ThreeGridNearCredit.md), and the seven physical changes. This is a conditional paper calculation for that pilot. It assumes the stated physical and suffix comparisons. It does not certify another row or supply a Lean proof.

The conditional upper is **9061721531 ticks** (2.109846457 μG), leaving **184278134 ticks** of the 9245999665 booking. Before tracking an outer the sum with the idle correction is 2.527574476 μG.

| Selected words | μG |
|---|---:|
| None | 1.996112651 |
| At least two | 0.033006856 |
| Only 4 | 0.000217009 |
| Only 8 | 0.012620137 |
| Only 12 | 0.016095507 |
| Only 16 | 0.028372850 |
| Only 20 | 0.019713145 |
| Only 24 | 0.003708303 |

Run `python3 -I -B docs/reduction/scripts/three_grid_outer.py` with the [Pairs](ThreeGridPairs.md) toolchain.

## Order of the comparison

First retain **all** chosen outer identities and their sites. Work on the positive labelled sum, with one chosen inner per required date. Use target-independent site caps, then pay the sign halves as in [Reserved](ThreeGridReserved.md). On each label bound successive specified sites using the gap from the preceding appointment. Keep minimum distances and simultaneous exclusions. Charge active endings after the last retained event, including any later unselected last outer as a separate possibility. Idle on an initially different label with no retained event costs at most q = 1324368767/1342177280 by [Old](ThreeGridOld.md), even allowing unselected outer flags. All other idle endings cost one.

Apply the exceptional singleton comparison of [Return rate](ThreeGridReturnRate.md) **before** summing away outer identities. Retain its order of sources, direct tests and formal visits. There is no intervening outer on a gap-nine return. A formal visit at the source preserves its preceding selected-inner sign test, its alias and the geometry on every other label. Keep the gap-nine return at two units on both alternatives from then on.

For a failed all-send test erase the outer and, if silent, the selected inner as in §3.2 there. To see that the comparison still works with the identities present, use the following bounds before pooling.

* Restoring the outer costs at most 1/512 and restoring the silent alias and turn costs at most 1/1024. They are on distinct labels. For either insertion, a later specified alias, outer or named site costs at most four times the older positive cap. The two gaps together are long enough to use the old base and the later kind is unchanged. This includes an earlier processed source whose formal return was erased. Its surviving departure can wait, exactly as in §3.3.
* For a final active ending, the restored price is at most 1/512 per lane before any optional later unselected outer. The erased record has at least 1/2048 per allowed lane. Here the erased sites are at most 18 and the silent release at most 19. The earlier release cannot have a late lane denial. If a later unselected last outer is specified, compare its site as the next appointment instead and keep its terminal fee.
* An idle ending can increase by at most 1/q on restoration. The total relative cost is therefore at most (42/128 + 14²/(128·256))/q² < 1/2, allowing the idle correction even on both labels.

Thus the visit budget in the failed case still suffices. In particular the split below is made **after** erasures. A term need not stay in the same class during the comparison. Use the slot vectors for the remaining ordinary returns. A selected outer between two appointments rules out a short return across that interval. For three or more short arrivals use two per arrival after the same comparison.

## Idle factor

Among 14−l different-owner labels at entry, reserve three exemptions for named roles. Count an additional exemption for every activation out of the oldest pool and every old active ending. A different-owner label with a first ordinary activation must use that pool. Every untouched nonrole ending active is also covered. Thus the implementation starts with q^(11−l) and divides by q per additional exemption. Duplicate exemptions and a negative final exponent are safe since q ≤ 1. A label with only selected outers and an idle ending needs one exemption too. In the coarse insertion charge its first factor four is unnecessary and covers 1/q. For the distinguished outer below explicitly divide by q if it ends outside the named set, either on activation or at settlement.

## Partition by words

The word of a selection is the word of the inner event. An alignment can have its alias at d−1. Carry the two pending failure bits as in Pairs. At fixed incoming and outgoing masks, the signed transform expands into a nonnegative sum over paths with the stated selections. Turning off selections in that word gives its empty-selection part, including the same outgoing deferrals. The difference is precisely the nonempty part. The same holds with prescribed arrival cohorts. On the 2⁻²⁴⁰ mesh, subtract the two ceilings and add one unit whenever the full ceiling is positive, even for ties. All subsequent operations round upward.

Keep zero, one and at least two nonempty words in the ordinary recurrence. Use its answers for zero and at least two. Recalculate each possible sole nonempty word d separately. For the underlying single-inner terms distinguish the first selection there. All its other selected outers are on different labels from this one, since the window spans at most four steps and two outer sites need nine. Use the usual coarse insertion charges on those other choices. Enlarge to subsets only after this bound. The correction below is uniform over which of the word's inner events was distinguished, so there is no factor counting distinguished choices.

## Which label can supply the outer?

Write P(v) for the site factor in Reserved, so one selection already pays 13·4·P(v)/2. Keep the sign half. For each eligible identity divide by 52 and multiply by its site cap relative to P(v). The alias window is max(7,d−1)…d+3.

* No entering live center, ordinary arrival or release in the most recent four sites can supply it. From a center departing within the word there is too little time. An alias and an outer in this window are incompatible in either order. A recent release has gap at most six.
* Among the remaining u, x and y labels after choosing arrivals, remove one. Each x or y choice uses ratio one. An old u choice uses the maximum of prim(v)/P(v) over the window, since any preceding release was at least eleven steps earlier. Sum these weights with the remaining multiplicities. The unused x labels merge into u, so removal from either has the same successor state.
* At d=20 also allow a previously sampled role. It needs to reach a marker by 29, hence v ≤ 20 and a preceding release no later than 11. At sampling, a role drawn from the pool through 8 has site ratio 1/4 and a role drawn from 9…12 has ratio at most one. Multiply each by four for the marker. Accordingly carry an extra copy of the sample weighted by the number drawn from the first pool plus four times the number drawn from the second. Divide by 52 at word 20. The label has already left the state. At d=24 there is no such possibility.

## Returning the distinguished label

Unless already sampled, hold this label outside the pools. There is no activation at d+4 since the gap is at most eight. At d+8 and later it would belong to the oldest pool by its original release. Allow one additional arrival with no binomial choice. Multiply the ordinary base by four at d+8 and d+12, and by one thereafter, when the gap is at least twelve. From this activation on, process it ordinarily.

At the end of word 16, either sample without this label or include it and choose one fewer other name. Keep the denominator 364. For a distinguished word 16 multiply its marker price by four. Earlier distinguished words have v ≤ 15 and need no increase.

If still held at settlement, allow idle or one active lane. For the outer itself charge 1/512, discounted by three when d+3+12 ≤ the earliest lane site (28, 32 or 36). Also allow an unselected later last outer. Its earliest site is d−1+9 and its latest 27, giving at most max(0,20−d) choices at 1/512² per lane including the site payment. Apply the same lane factorials and first-word admission test as for ordinary activity.
