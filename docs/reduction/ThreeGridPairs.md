# Pilot upper with both children

Paper upper for row 10, j=27, width 16 using [all six changes](ThreeGridChanges.md). Use the [scale 1/2 policy](ThreeGridStopping.md) at degree fifteen for all three shapes. Only zero restart without an extra is eligible. Run `python3 -I -B docs/reduction/scripts/three_grid_pairs.py` with the [word multiplier setup](ThreeGridMany.md). The script uses exact signed arithmetic for the word transforms and rounds positive coefficients upwards at mesh 2⁻²⁴⁰. The number is a sufficient charge for one cell. It cannot establish a shortfall.

The result is **1759135340579 ticks** (409.58062 μG rounded up). The ordinary sum contributes about 407.64737 and the two-silent-exit sum 1.93324. This is too loose to decide the booking. The one-center whole-word survivor terms are checked against the independent exact-mask calculation.

## Observations to keep

At a fixed target let σ be one minus twice the corresponding target turn. A selected [inner witness](ThreeGridInner.md) at date v−1 has twice its relative site at v equal to σ at v−1, since a visit is forbidden there. Choose an outer witness too, allowing all fourteen choices. Its doubled relative site at v is three times that sign. Drop the least-index restriction after recording the chosen inner. A selected witness must still have a direct failure at v−1.

Follow every centered stretch and every singleton bid or visit as in [Pilot](ThreeGridPilot.md), now allowing returns. For an inactive label each of these starts at an alias at v with doubled relative site ±1. At the sign of the current turn keep a singleton visit or send. At the opposite sign keep an alignment starting at v+1 or, if selected as inner, a silent exit to unit distance at v+1. The four alternatives each require one specified turn. Relax compatibility between the two target signs for a selected inner. Include the lost final singleton send and the silent entry into alignment at the cut. A first alignment from another owner or after release must come from one of these aliases. All unselected silent exits can be ignored. Their turns are still included in the prefix counts for subsequent appointments.

For a different owner the conditional cap per site at v is

    max(1/2048, (ceil(16·2^v/2049) − floor(2^v/2049)) / (15·2^v)).

There is no alias before 7. An outer site at 6 would require the two extreme prefixes attaining distance 1023. Their last target turn has the wrong sign. From a unit or double-unit release, reaching either type of site takes at least nine turns. With r free turns a specified site costs at most ceil(2^r/2049)/2^r, at most 1/512 from nine turns and 1/2048 from eleven. From an outer site the next relative difference has magnitude at most four, so another appointment still takes at least nine turns. This includes the three named markers, which are at distance at least 1021.

## Removing selected outer sites

Insert any h required outer sites on one label before its next retained appointment. Each costs at most 1/512. The next appointment, whether alias or marker, costs at most 1/512 in place of a positive cap at least 1/2048. Hence allow 1/128 per inserted site. All these are conditional interval counts on fresh turns. They apply equally when summing prefixes to a fixed key. The zero marker entries below are geometric impossibilities for every intervening suffix. No insertion can create a return inside the forbidden gap. Summing the fourteen outer identities gives A=14/128 per selected inner. For an idle ending the next appointment factor is unnecessary.

For active cold endings use the last projected flag. In bounding a peak, all prefixes through the last retained site determine their preceding observations. The absence of later flags fixes the rest of the projected record. This allows summing the prefix counts over records and then taking one suffix bound per prefix. The selected W tests are fixed for this comparison. The following cases concern ordinary labels only.

* After a last direct flag at u, without a later selected silent exit, the rate costs at most the smaller of 1/512 and the fresh density at gap 28−u. For an untouched label take the different-owner cap at 28. For a last selected silent exit at v+1 with no intervening outer credit, use the fresh density at gap 27−v. This works even for a previous direct flag since departAt chooses the cheaper price.
* A final outer flag with no later selected silent exit costs its prefix times 1/512. If a chosen outer itself ends the record, its 1/512 insertion bound leaves a factor 1/4 after dividing by 1/128. This fits the terminal cap 1/2048. At fixed outer choices this alternative replaces the ordinary ending after the previous retained appointment. Also allow an unchosen last outer at any of 21 sites, adding 21/(512·512) to the active cap. No such outer can follow a release after 20.
* If the last flag is outer with a later selected silent exit at v+1, its peak at the outer site need not pay the inner probability. Instead allow

      H(v) = max(0,v−15) · (1/512 + 1/(4·14)) / 512.

  Indeed the flag site is between 7 and v−9. For an unchosen site pay 1/512. For a chosen site pay 1/4 as above and save one factor fourteen since the label at that site is prescribed. For several such labels the prescribed sites must be distinct. First sum over valid assignments with these identities fixed, then bound the count of site choices by the product of the individual bounds. Charge H directly as the active coefficient of the silent choice, retaining its inner selection factor A. Do not multiply H by a further alias probability.
* Two selected silent exits after that last outer require the exact sites 7,16,27. After a silent exit the unit separation needs ten further steps to reach another alias. There is room for at most one label with this pair of selections because W is single-valued. In a separate sum set one label aside as active, require direct failures also at 15 and 26, and pay 14·H(16)·A². Its earlier direct service is impossible before the outer at 7. The other thirteen labels and the three named roles among them are still priced in the ordinary calculation.

The A lane restriction is used on the roles and the direct releases at sites 25…28. All other ordinary cold payments allow A. A direct release after 20 cannot return to an alias or outer before the cut. Thus its active ending can be taken immediately instead of admitting that label back to the inactive pool.

## Whole-word multiplier

At a word starting at d, assign each upper event to the word of its singleton or silent exit turn v, or to the word where its alignment begins at v+1. Include alignment at 28 in the final word. Consequently a selected inner can pay for a missing direct test at v−1, which may be one of the last two slots of the preceding word. Carry a two-bit mask of direct failures still requiring witnesses. At a boundary, defer only the slots whose witness will be in the later word.

In [the script](scripts/three_grid_pairs.py), F is a subset of slots required to fail directly, in addition to the fixed misses. For any such test set forbid a visit there and require the helper to lose the comparison at every tested send. Average over **whole** target and helper rank words. Each possible selected inner at a permitted slot gets a multiplier A. A silent exit must be selected. Other activations may be unselected at weight one. Drop sign constraints on selection, and allow any nonempty set of selected inners for a missing slot.

For a nondeferred slot let f be the indicator of direct failure. Writing Z for the expansion with optional selections there and 1 for the expansion without selections, the desired expansion is

    (1−f) + f(Z−1) = 1 − 2f + fZ.

Here the selection-free expansion omits paths requiring a selection. This explains the signed factor −2 in atoms. Slot three has no selections in its own word except at the cut, where it is a fixed miss. Use 1−f there if not deferred. An outgoing pending slot requires f and no selections in the current word. An incoming pending slot uses Z−1. There are no selections at any other earlier slot. Multiply these signed tests before summing the rank law. A mask is specified for each boundary, so the real choice of one label per selected slot occurs among the retained positive terms. The [integer multiplier](scripts/three_grid_pairs.cpp) checks nonnegativity before rounding. Its variables record active, centered and a special count for marker candidates at 16 or restricted active labels at 24. Truncating the marker degree at three preserves the retained coefficients.

## Counts and settlement

Start with at least one aligned owner since the first pass cannot be covered by a pair. Track l live labels, u unused or released through d−12, x released during the next four sites, y during the next four, z in the most recent four, and h already assigned active. A new activation uses the conditional cap above for u and four times it for x or y. The latest group z cannot return, even at v=d+3. Choose entering subsets with their binomial factors. The word ends with the unused part of x merged into u and the exits shifted one group.

At site 20 choose the three named roles from inactive originals. A live center cannot reach the required distant marker at 28 or 29. Nor can a role have a direct activation or selected inner from 20 onward, since a subsequent marker needs at least ten steps from an alias. For a departure at a site no later than 16 the rate per marker is at most 1/2048. For sites 17…20 take the following factors relative to that rate.

| Departure site | Distance one | Distance two |
|---:|---:|---:|
|17|1|1|
|18|2|2|
|19|2|4|
|20|0|4|

These follow by interval counts. For the unit-distance gap of nine the script checks impossibility for every target suffix oriented to zero at 27 and every possible marker, also checking the zero entry. Select the recent roles in the polynomial of the word starting at 16 and complete the subset from the older pools. Divide by choose(14,3) and use the ordered role count once, including in the special sum where one ordinary name is already fixed. This is symmetry of the relaxed bound after dropping the ordering of inner witnesses.

At 28 pay the cold active cap 1/2048 plus the unchosen outer allowance on the oldest pool, and 1/512 plus that allowance for releases at 17…20. The silent exit at site 20 can cost 1/256, so add its full fresh alternative already in the word starting at 16. Other late silent choices carry their fresh cap directly. Idle alternatives cost one per retained prefix. Add the imposed center and multiply the three role factors as in [Handoff](ThreeGridHandoff.md), now including the grade-zero far at 1/512. Fold colors by choosing A only from unrestricted labels and choosing l named labels in B. D has zero continuation here. Use the first step with marks−early≥l and the common suffix from 32, as in [change six](ThreeGridChanges.md#6-named-b-at-the-first-transition).

## Pilot after change seven

Use `python3 -I -B docs/reduction/scripts/three_grid_pairs.py --silent`. The same pilot with [silent credit](ThreeGridChanges.md#7-credit-a-selected-silent-inner-exit) has a sufficient price of **120862070922 ticks** (28.14040 μG rounded up). It uses the same policy, the same appointment caps and all three shapes.

Replace the silent exit polynomial by the unit-release polynomial of a visit, retaining the selected inner multiplier and omitting the free direct hit. This is valid for every unmarked original. A selected silent exit more recent than all flags is now a common-site departure. A subsequent flag instead supplies the later credit. Thus a last outer fee never ignores a later selected silent exit. Both H and the separate two-exit calculation disappear. The ordinary cap on the cohort released at 17…20 now suffices even for a silent exit at 20. All active departures at 25…28 in this calculation are denied A. The roles keep their old treatment because the role factor uses the actual generation marker and the earlier silent path is still included in the prefix to that appointment. The upper still allows every return and every unchosen outer covered by the previous interval bounds.

This bound concerns one cell and still exceeds its individual booking. It neither certifies nor disproves the provisional row allocation.
