# A positive prefix comparison for the direct grant

This closes the bookkeeping of the early ordered prefix on paper under the independent helper law. Two inputs remain external to this comparison. One is the numerical upper for each suffix starting with the specified live team and first-use allowances. The other is the separate treatment of the dense and large cells. The floating estimates for these inputs are not proofs. The scope here is the ordered part of `plainQ53M8` in [the load comparison](Uniform2754ChainRepairPhysicalPlain.csv). Money below is in μG with lower prices preferred.

## Statement and accounting order

Fix the width and physical load q from 29 through 53. Fix in advance any subset of first-miss cells (t,m) supported by the direct-grant menus. The allowed dates are 4 through 26. Sizes are 3 through 8 at loads through 34, through 6 at loads 35 through 45, and 3 at higher loads. Take the event of success with the actual **first** deeper miss and selected minimal first cover in that subset. Dates and sizes form a disjoint partition of the event. For this reason its probability is the sum of the corresponding actual cell probabilities.

An upper bound is the following sum.

1. One exceptional probability for too many physical qualifiers, before any witness choices.
2. One sum of omitted positive-prefix masses, before summing over choices of a first cover.
3. The ordered sums of retained branches for the chosen cells. Use the regular prefix and the grant-through-cut rows, the full forced-direction charge, the padded thresholds and the four-window suffix.

Choose the subset by any fixed cost comparison on cells, for example the one used in the CSV. Charge the complementary actual cells by the dense or large alternatives independently. This works even if some relaxed certificates in either calculation would also certify an event in the other calculation. An unrestricted upper bound that already sums over every possible first cover cannot be used to charge omissions just once. The event must still be partitioned by the true first miss and the selected size when the first two debits are taken.

## What the forward masses bound

Keep a set of actual assignments to each prefix node. The root contains the event just specified, with the physical exception removed. A node has a larger cylinder of sampled data. This specifies the target path through the current boundary, each label's root status and the paid contacts and departures, the direction bits spent at those departures and the finished rank words. A noncentral unused root keeps its root uniform among the other sites. For a released label all directions strictly after its last spent bit are free. An idle label has **no negative condition** about other intervening positions in the cylinder. Future target bits are free. Actual assignments may satisfy additional silence, first-miss, future and tie conditions. Never condition a point bound on those extra restrictions.

Split any finite rank or direction alternatives until the remembered fields are fixed. What remains is a product of independent free suffixes, conditional on the recorded target. To each real label attach a reserve multiplier r≥1. A gap-one departure needs one, an alias departure may have two prepaid, and an outer may have four prepaid. A retained premium owner has one instead, with the larger rate supplied by its cohort. The node mass is the probability of its cylinder times the product of these multipliers. This mass is at least the actual probability represented there. Before averaging new target bits the next unused rank words are independent by the underlying model.

The induction invariant for an aggregated state is that the sum of node masses assigned to it is at most its stored weight. The following local arguments establish the invariant without requiring the actual assignments to be uniform after selection.

* At initialization split according to the exact center set. With c centers its combined mass is binom(q,c) u^(−c) (1−1/u)^(q−c). At later boundaries all true centers are kept. Every other new center must have entered from an alternate because these and the previous center are the only parents of a target coordinate.
* In a regular word take the actual direct failures. Before a deeper miss choose one pair at each such failure. A last failure without its pair yet checked sets the flag for the next word. The word containing the deeper miss is selected separately, with no pair at that miss. Ties among providers can be settled by a fixed order. The true assignments mapped to each choice form a subset of the corresponding cylinder with that tie rule and unused avoidance erased.
* A label already centered is followed until it departs. On a first noncentral contact record the exact slot, site and outgoing bit. Record all direct visits, sends and transitions into the center, as well as both owners of each mandatory pair. An optional silent contact can be ignored because it serves no test. A mandatory silent inner is kept. A departure leaves displacement of magnitude at most four. No such departure can reach another alternate in this word, nor return to a center. Hence a newly recorded owner has a single activation, and simultaneous selected roles are distinct. Through the immediate next word no activation from the just released cohort is possible.
* For a new activation of label i its conditional cylinder factor is at most its point-bit rate times its old rᵢ. This consumes that multiplier exactly once. Unused labels can keep their old reserve. Give each new release the fresh multiplier dictated by its branch. Dividing the new node mass by its parent's mass cancels the consumed multipliers. This is why a prepaid alias counted with an ordinary rate cannot also demand its old factor from some other label. If a previous reserve is no longer needed it can be dropped.
* For fixed new label slots first sum over the assignments of the early and late roles. A label contributes one factor 1+aX+bY according to its two allowed point-bit rates. Extract the demanded coefficient. The mandatory roles in each half are ordered, giving the two falling factorials in the local kernel. Every remaining activated label receives one of the ordinary entries of its half. Separate labels always use separate factors. The choice of symbolic slots for prior cohorts is made before selecting this block's activations and can be different for different parent nodes.
* In the target word each mandatory inner uses one of the two possible alternate sites. Reflecting the incoming sibling if necessary, the two outgoing choices when the new target bit is zero give a visit or an alias send. With target bit one they give entry to the center or a silent gap of one. The fresh target turn is fair. For a fixed preceding target bit, the mapping of the entire fresh direction string to successive turns is bijective. The earlier point rates are uniform in the prescribed sites. All remaining direction dependence in the block is now in the turn tests or relative helper choices. The inner averaging factor one half cancels the two choices of the mandatory outer bit. This calculation requires a full sum of the enlarged cylinders before any downstream condition is reimposed. In particular the flag is an incoming requirement, not conditioning on a turn of the next word.
* Multiplying by the fixed-sum rank indicators gives nonnegative histories. With no pair and b alias prepayments the ordinary polynomial F(b) has nonnegative coefficients, one term per history. Splitting off F(0) and (F(2)−F(0))/2 leaves respectively zero aliases or one unpaid alias among the positive number of aliases. With a mandatory pair divide all the outer prepayments by four once, retaining one unpaid outer. All other alias and outer multipliers have been paid. The cut word before a nonaligned first miss prepays all new ones. The direct [rank identity check](Uniform2754ChainRepairPhysicalPrefix.md) calculates these same local factors by entire words before inclusion-exclusion. A signed summand on its own never carries a node mass.

These arguments give a common positive upper transition for every parent cylinder of a given state. Children may use larger cylinders than the actual assignments. The proofs only require an upper bound on their **sum of masses**, which follows by the rate and reserve calculation above. Thus replacing the sum of parent masses by its larger stored aggregate at the next step is monotone.

## Cohorts, eligibility and the cut

The short displacement test in `d03_slot_check.py` follows by enumerating the interval of possible next residues from an offset ±d. After a free bits these are ±2ᵃd−z+[0,2ᵃ), with z the target's suffix, reduced modulo 2049. A position-bit rate is half a point rate. For each block half, in units of 1/2048, the most recent cohort x has zero, the preceding y has (0,1) with the retained alias premium at (0,2) or outer premium at (4,4), and z has (1,1) with possible premiums (2,2) or (4,4). In the outer-tagged y cohort one may use (1,1) for the other prepaid labels. These are precisely upper rates. A still older release uses at most 1/4096 per point-bit from eleven free bits. An untouched root uses the conditional residue bound after excluding the target root. Before u·2ᵃ reaches 2048 the possible boundary outer at distance 1023 has the wrong parity. After that the conditional count is at most ceil(u·2ᵃ/2049)−floor(2ᵃ/2049) among (u−1)2ᵃ strings. These rates include no conditioning on nonuse.

At a regular boundary let r be the new activated count and k the previous center count. The k+r real labels, previous x and true remaining y all qualify for the physical twelve-position test. Hence k+x+r≤28 and the true remaining y count is at most min(y,28−k−x−r). Use that upper count for the successor's oldest group. Put a surviving premium owner in its premium slot. When it was used that slot can be given to another label. Larger groups can be filled with older labels since an oldest-group rate dominates an untouched or older one. Only this oldest group may be fictitiously enlarged. Next-block x and y are exact. At an interior first miss merge the two older groups with upper count min(y+z,q−k−x−r), retain their two largest required premiums or just the larger one for a singleton. No further 28 cap is put on the new population.

For the interior first miss stop the direct checks at t. Keep all physical activations through t, and among later arrivals in the same word keep only necessary survivors at its end s. Existing centers are still followed for their survival counts. Every selected physical activation is a true contact within the word. A post-miss survivor via the common child belongs to the added helper. The three shallow markers through generation four cannot be among the k+r actual activated labels. A prior departure in this word leaves at most two free bits before the miss, short of the eight required even after adding four. Before an independent marker a direct visit to the continuing cone or alternate in it is excluded by the separation check. The shared case is handled by the added helper. This proves the interior k+r≤q−3 filter. At t=4 the first word is aligned and has no alternate activations. Its simple assignment polynomial is given in the prefix audit.

At nonaligned t, the grant word introduces a fresh independent center with a uniform artificial direction string through s. No rank of this new center appears before the cut. The ordinary obligations through t and the real retained activations are independent of that artificial string. The position of the near marker, and the choice of whether to follow it inward, may depend on future paths. For a retained first cover with near generation j, force only the prescribed j directions, paying 2ʲ once, and couple its next bit by reflection as in the [entry argument](Uniform2754ChainRepairPhysicalRisk.md). If j<s−t the later bits carried by the added trajectory are fresh after its contact or fresh spare bits. If j≥s−t the remaining prescriptions are paid after the cut. For an **omitted** branch the entire future requirement is dropped. Any allowed through-cut string then costs at most 2^(s−t)≤8 against the independent reference, even if the choice is adaptive. Indeed, for fixed physical data the maximum of eight nonnegative indicators is bounded by their sum. The real activations have already been unioned in the row. No choice of the first marker owner or shape needs to be made in this omitted branch.

## Why pruning costs one incoming mass

Think of the backward price at a node as the upper bound on the **union** of events still assigned to that node, divided by its cylinder mass including reserves. Its price can always be reduced to at most one, or to eight immediately after the artificial partial-word string has been averaged. Each time a nonnegative expansion is performed its terms may overcount the same physical assignments. The price for an omitted node is paid before that expansion. Equivalently, in the forward calculation evaluate this union along the tree until the first omitted node, and stop there. The total contribution of these stopped branches is bounded by the sum of the stored masses at the stopping nodes with the stated factors. This proves the clipping rule without a multiplicity factor for the number of future possible dates, sizes, labels or witnesses.

For a truncated activation tail at a regular incoming state, require only the existence of r distinct real activations, where r is the first skipped degree. Conditional on the recorded target, each such owner can be charged by the sum of admissible contact probabilities for either half. In a half there are two slots, three sites and two bits, so 16 times the point-bit allowance suffices. Write pᵢ for this sum **before** its reserve. A union over subsets of r labels costs at most

    (∏ᵢ rᵢ) · [Xʳ] ∏ᵢ(1+pᵢX) ≤ (∏ᵢ rᵢ) · (Σᵢ pᵢ)ʳ/r!.

Every higher occupied degree already has such a subset. No summation of independent powers for the later degrees is needed. For l old labels, untouched rate p, and tagged cohorts y,z, the code's choice

    μ = 16 · (2lp + (2z + (1+[tag_y=2])y + 12)/2048)

bounds the sum. Twelve covers both largest premiums. No artificial center is included in r. The recurrence `omit ← omit·μ/(r+1)` therefore bounds the one possible discarded tail at the node. An entire incoming-state omission and a tail omission are mutually exclusive.

At most J = 2·27·binom(32,4) = 1,941,840 incoming states can be tested at a date. Seven dates and six aligned last-failure tests of one flag give (7+3)J places to discard small mass. For a partial end the number of places is bounded by

    H = Σ_{k+x+r≤28} 2·27·(r+1)·(29−k−x)·(r+k+2) = 661779072.

The factors respectively bound the prior flag, tags, split of r into early and late, merged cohort count, and survivor count including a synthetic center. There are at most 21 partial ends, with factor eight for the adaptive string. Thus an exact-arithmetic schedule using threshold ε at load q may reserve

    ((7+3)J + 21·8H) · ε.

This is a deterministic upper bound on omitted prefix mass. It does not require a log of visited states. Using zero threshold is also valid. As a check, the unpruned q=29 replay gave exactly the same 247,680,626 ticks over the eligible positions and sizes for the plain route. The displayed comparison uses the positive thresholds in the reproduction files. Actual finite-precision arithmetic still needs upper enclosures when deciding whether to prune.

## Retained branches and nonnegative schedule

At this point every retained branch carries actual selected contacts through the cut, with its larger cylinder as above. Use the per-label linear factors of the [first-use argument](Uniform2754ChainRepairPhysicalRisk.md) for the m markers and unmarked initial contacts. These serve as a *joint* bound on the remaining observations after this prefix. They do not resample the whole path. In particular a first marker whose appointment lies after s is charged at the appointment before its first independent later use. At the old owner's first use the position fee consumes its remaining reserve. A repeated use then starts at that actually assigned position. The live count k at s is exact, even when additional histories with unmarked arrivals were dropped from the cylinder. When a later positional argument requires noncentrality, intersect the actual event with that requirement before applying the enlarged rate. It only removes paths.

For every parent and every allowed activation and rank row the nonnegative history polynomial above supplies its next-state coefficients. For each selected first cell the coefficient of the first-contact polynomial, the falling factorials assigning distinct labels and the suffix prices are nonnegative. Take their sum over the chosen cells at the corresponding retained stops. Backward through this finite tree use the minimum of one and the sum of each regular continuation with its first-miss exits, including the stopping charges. Equivalently expand those minima away at retained nodes for the more expensive forward upper. Summing from the binomial roots yields precisely the retained ordered sum plus the two exceptions. This constructs a nonnegative schedule at every state and proves its sufficiency conditional on the entry and suffix majorants. There is no need for disjointness between enlarged witnesses or any positivity assumption on individual signed transform terms.

## An independent overflow bound

The charge uses only the physical experiment and one necessary ray from each of seven ordinary siblings. It does not use the numerical guard table. Write W=2049 and f(j)=ceil(u·2ʲ/W)/(u·2ʲ). At e∈{12,16,20,24,28}, set s=e−12. A qualifying label is centered at s or occupies one of the two alternate sites or the outer site at some date s,…,e−1. These are sufficient to include all active labels in the last three words. The tests at e=4,8 and the initial root count are already included in e=12. Given a fixed target each label qualifies with probability at most

    p(e) = f(s) + 3 Σ_{s≤j<e, u·2ʲ≥2048} f(j).

Thus the probability of at least 29 qualifiers is at most binom(q,29) p(e)^29. At e≥16 this is small enough unconditionally. At e=12 additionally use the following necessary condition on the late suffix. Given all helper data through 12, the distribution of a helper site at 37 is at most W·ceil(2²⁵/W)/2²⁵ times uniform. The fresh directions after 37 are still independent. Conditional on this past we may therefore bound the joint probability by the 53rd power of the ratio times the probability under 53 uniform labels. Enlarging the load is valid because adding a helper only adds ray contacts.

Translate the target at 37 to zero and double this translation at each layer. Fix its next seven bits as the integer d. For sibling i from one to seven the sibling coordinate is (d shifted right by 7−i) XOR 1. Follow child zero at each next level until 46. Success requires one visit or send on each ray. This follows by repeatedly selecting the zero child in the defining two-child join. Grant every send at every rank and both children and all four grandchildren of every helper at 44.

A uniform helper is an integer z in [0,W·128). At relative date a≤7 its position is floor(z/2^(7−a)) mod W. To reach the chosen ray at relative date j∈[i,9], put a=min(7,j−1). Its position at a must solve

    2^(j−a) · position + b = 2^(j−i) · sibling   (mod W),   0≤b<2^(j−a).

Enumerate those residues and mark the corresponding z by bit i. If c(S) is the number of helpers whose mask is contained in S, the exact count of 53-helper lists covering every ray is

    Σ_{S⊆{1,…,7}} (−1)^(7−|S|) c(S)^53.

The maximum over all d is attained at 60. After the likelihood adjustment the probability is below 0.00101, uniformly in the full target. The computation uses integers and rationals throughout. It makes no independence claim across rays. The e=12 event is tested on the original path before witness selection, so conditioning on its past places no restrictions on the independent helper tails.

## Numerical consequences and reproduction

[Exact calculation](../generators/Uniform2754ChainRepairPhysicalPositive.py) · [Amounts by load](../data/Uniform2754ChainRepairPhysicalPositive.csv)

| Largest ordered q | Overflow ticks | Omitted ticks | Combined μG |
|---|---:|---:|---:|
|45|3838780|135588|3.790253|
|49|3943116|135776|3.889935|
|53|3951096|135788|3.897557|

These costs are rounded upward per load. Treat them as extra if unsure about overlap with previously reserved exceptions. At q through 53 and m through eight the plain forecast plus both exceptions is 895,508,288 ticks, or 40.086132 μG above the original complete reference. This is a conditional target. The exception arithmetic uses exact prices, whereas the retained price still uses floating proposals. No adjustment for a new downstream weighting is included.

    python3 -B Uniform2754ChainRepairPhysicalPositive.py /tmp/physical-positive.csv
    cmp /tmp/physical-positive.csv Uniform2754ChainRepairPhysicalPositive.csv

The proof uses the paid contact bounds, fixed-sum rank identity, release ages and first-use argument described in the two companion notes. Outstanding requirements for a verified result are a formal implementation of those comparisons, the numerical suffix and terminal upper tables in matching units, and proof of the separate dense and large ceilings used on the complement.
