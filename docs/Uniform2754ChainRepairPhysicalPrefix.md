# Prefix audit for ordered complete covers

The [load estimates](Uniform2754ChainRepairPhysicalRisk.md) use the following prefix comparison. The audit is mathematical and computational. It is independent of Lean compilation.

## Direct check of the signed rank rows

The [check program](Uniform2754ChainRepairPhysicalPrefixCheck.py) compared the generated rank coefficients with a second enumeration of the physical word pairs. It matched 252,207 ordinary rows, 8,698 rows granting the rest of the first-miss block, and 216,473 rows stopping at the next miss. This checks first moments only. Each coefficient vector has separate stay and leave entries for a center, an early arrival, a late arrival, every mandatory inner and (when present) the added center. Grouping by the entire vector before comparing integer weights gives equality after raising the center and arrival factors to **any** powers. The separate top comparison agreed on the binary64 rendering of all 1,305 coefficients through 28 initial centers. It also checked 17,941 minimal shapes of sizes 3–10.

For a target word y, a subset R of required misses and a four-bit interval I, let F(I) count helper words whose digit is strictly below y at every index of R∩I. Use the actual word weights. Work in units 1/(16r), where r is the total word weight. For a center starting immediately before slot i the stay count is 2ⁱ F([i,4)). The leave count is

    Σ_{i≤j<4,j∉R} 2^(3−j+i) F([i,j)).

Departure at j directly visits the required sibling. It is impossible if j∈R. For a position-bit arrival in slot j there are two possible source positions and two outgoing choices. A visit adds 16r when j∉R. An alias send adds 16 F({j}) times its prepayment. Arrival into the center adds the two center counts starting at j+1. The fourth branch is silent and is needed only for a mandatory inner. It adds 16r to the leave count. Beyond a stopping slot an optional newly activated helper is needed only if it survives, so its leave count there is zero. Existing helpers retain all their stay and leave possibilities on those granted slots.

For obligatory misses M, take R⊇M within the tested slots with sign (−1)^{|R−M|}. This is inclusion-exclusion of other failures on exactly the same path family. Only then group equal vectors. The calculation never applies a monotone bound to a negative term. At a mandatory pair the inner site of the previous failure is fixed by that failure's orientation. Of the two candidate source positions for the four inner branches exactly one is this prescribed position for each next target bit. Averaging over that fair bit gives one half. The outer has a prescribed site with either outgoing bit and contributes two in position-bit units. These factors cancel before the outer prepayment. For concurrent pairs, target turns after the incoming side are independent since the turn string and initial bit determine the direction string bijectively. This step needs the downstream point bounds to be independent of the actual orientation. Paying the full forced-direction cost is sufficient at the first deeper miss.

With no mandatory pair, real alias-send histories contribute a polynomial F(b) in their prepayment b with nonnegative coefficients. Use F(0) for zero such sends and (F(2)−F(0))/2 for positive counts, reserving one alias premium. With at least one pair retain one outer premium by dividing the prepaid weight by four. Other alias and outer premiums remain paid. In the word containing an interior first miss retain no new premium. These are operations on the positive histories. They explain the subtractions and divisions in the ordinary table builder.

## Which labels can be counted

For a block at time d a true traveler is either initially centered, activated at an alias or used in a mandatory pair, or irrelevant until its next prescribed point. Silent choices can remain unmarked when they provide no required service. A selected physical activation counted through the first-miss cut needs a real contact. A synthetic center does not require a physical activation. At the end of the regular block the newly released group and the two preceding release groups each fit into the physical contact test over the last twelve positions. On excluding at least 29 qualifying real labels, k+x+r≤28 and at most min(y,28−k−x−r) of y can be retained in the oldest group. Fill any excess slots from old labels. This is valid after the current activation coefficients have been formed because the enlarged cohort has a point-rate allowance at least that of an old label. If the premium owner survives, match it to the corresponding slot. Otherwise giving this premium to a different label is conservative. Oldest-cohort multiplicity here is an upper count, never a statement that the labels were independent redraws.

For an interior first miss, merge the two preceding older cohorts after the last activation and keep up to min(y+z,q−k−x−r). There is no new 28 cutoff on this combined cohort or the added helper. With one remaining slot retain the larger of the two premiums. At lag three the older tag can still require the allowance four because its minimum age at the miss is nine. At smaller positive lag its age is at least ten, so two suffices. Sizes 3–10 have at least three markers through generation **four**, and maximum generation at most m−2. In an interior first-miss block these three cannot be among the physical k+r. A release in that block has at most two prior free bits, too few even with four more. An earlier continuing center cannot supply those alternate sites. The only shared subsequent event is serviced by the added center. Thus the upstream filter k+r≤q−3 has sufficient slack. At t=1 the minimum feasible generation is at least four, whereas every shape in this range uses some generation at most three.

The preceding arguments describe the intended comparison. A full physical certificate still needs to build the selections on the same paths, show that dropping unmarked choices preserves every required service or produces a positive enlarged history, and connect the added center to the first-marker account. The coefficient check alone cannot establish those facts. It also does not check floating propagation in pack_high.cpp.

## Reproduction

    P=$(mktemp -d)
    python3 -B pack_high_prep.py "$P/ordinary"
    python3 -B pack_high_partial.py "$P/partial"
    python3 -B Uniform2754ChainRepairPhysicalPrefixCheck.py "$P/ordinary" "$P/partial"
    python3 -B d03_slot_check.py
    python3 -B pair_second_prefix_check.py
    python3 -B separation_check.py

## Order of the two unions

First classify the physical path, choosing its first missed coordinate, one shape, actual owners and actual service witnesses with a fixed tie rule. Remove the physical overflows and first omitted prefixes here. A missing prefix is paid once by the total probability of its incoming state or of hitting the omitted degree. A union over unrestricted shapes followed by dropping their shared prefix would charge the same mass repeatedly. In particular a proof through `filteredPrice` needs either restriction of its input event to retained histories, or the corresponding restricted version of the same counting argument. The unrestricted conclusion alone does not justify pruning.

For a cut in the partial word, discard all tests beyond the cut before charging the omitted mass. There are at most q choices of the provider of the common send, plus a spare word when no such send is needed. There are at most eight strings for the synthetic center through the cut. Replacing the selected string by independent bits costs at most eight by averaging over all strings. There is no additional eight for a second choice of string. Sum over the possible providers, transferring a fresh whole rank word to the synthetic helper in the shared-send case. In the direct grant variant, no synthetic rank is read in that word and only the survivor count at the cut is relevant.

For the remaining histories, retain the prescribed marker sites and assign every active label to its subsequent uses before relaxing any earlier avoidance. Slots with no service after the first failure can be left unmarked. An activation after the failure is still needed if it supplies an actual survivor at s. If the marker itself supplies that survivor by the boundary action, this survivor is the added helper. The three protected shallow owners are therefore distinct from all true activated physical labels. The first-activation costs for the new labels apply without conditioning on earlier silence. Reprice a used label only at its next point after its own last paid bit, then continue the suffix on that same label. Summing the larger positive histories, including extra paths made possible by relaxation, is now legitimate.

## Direct grant through the cut

Rather than partitioning by the next miss and waiving every branch, one can grant all later positions through the cut immediately. This removes the need to exhibit any non-surviving contact after the first failure within that word. It is a different upper sum and can be smaller. The new calculation applies the same two-output mask generator for every q. It also uses the dense or large alternative through t=3, removing the only unaligned top inputs.

For m≤8, the t=4 input itself is just an aligned first-block transfer. No earlier alternate contact can occur since even 64·2³ is below 1024. For c original centers and i still centered after the failure, the new center count is i+1. The c−i departures have gap one and at most three free bits to the failure. Since j≤6, their age at a marker is at most nine, below the first feasible age of ten. The marker assignment therefore draws only from the q−c original noncenters. For f additional positions use

    (q−c)↓m · Σ_a binom(f,a) (c−i)↓a (q−c−m)↓(f−a) 4ᵃ · (g/2048)^(m+f).

This is exactly the t=4 case of pack_high_top.cpp. Four in place of the ordinary two is conservative. Thus no separate interior top argument is needed. At sizes through eight the initial template family has 1,416 shapes rather than 17,941. With sizes through seven it has 414.

### Numerical alternatives after granting all partial positions directly

Each line replaces the reference 853,474,933 ticks for complete covers only. The [per-load file](Uniform2754ChainRepairPhysicalPlain.csv) also includes other size cutoffs. The plain calculation charges the full forced directions. The sym calculation additionally assumes the orientation reflection. Positive gain increases room.

| Largest ordered load | Largest ordered size | Plain ticks | Plain gain μG | Reflected ticks | Reflected gain μG |
|---|---:|---:|---:|---:|---:|
|45|8|1,173,576,185|−305.272343|884,750,486|−29.826692|
|49|8|988,274,301|−128.554695|685,620,137|160.078808|
|53|7|980,875,938|−121.499066|675,195,800|170.020230|
|53|8|891,421,404|−36.188575|574,334,940|266.208642|
|53|10|871,166,033|−16.871548|553,007,968|286.547627|

The q53 m8 plain case gives a conservative mathematical target. The q45 m8 reflected case is an alternative if high-load suffix cost dominates. Both exclude the unaligned top and the special next-miss witness. At q53 m8 the two reflection choices differ by 302.397217 μG. That saving is available only with the orientation argument, without changing any mask, population or width threshold.

The direct grant has at most 21 outgoing partial cases across blocks. No rank from the synthetic helper appears before the cut, so the mass omitted through these cuts needs at most a factor eight for its direction string. The estimate from the state count in the risk note is then below 0.130626 μG for q through 53. It is legitimate to keep the larger five-unit sensitivity until the physical omission argument is checked. The separate overflow allowance remains necessary.

After building the [risk comparison](Uniform2754ChainRepairPhysicalRisk.md) with control directory D and padded directory P, run

    python3 -B Uniform2754ChainRepairPhysicalPlain.py "$D" "$P" --rebuild --output "$P/plain.csv"
    cmp "$P/plain.csv" Uniform2754ChainRepairPhysicalPlain.csv
