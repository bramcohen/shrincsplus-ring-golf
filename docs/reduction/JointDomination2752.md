# A simultaneous domination argument for the joint tests

**Answer to (a).** Use finite positive measures, with a separate inequality
for each next label and a backwards induction over blocks. There is a
closed-form conditional proof below. The remaining mathematical work is
to realize its local hypotheses on the actual tickets. The 6.3·10³¹ bound
in JointStatus is an upper count of potential indices, not a request for
that many evaluations. An unconditional stochastic order on conditioned
draws is neither needed nor justified.

## Statement and shared invariant

Fix one case and an initial center set I. Use an arbitrary nonnegative
terminal test F on the list of eleven successive states and the offset
word o. For each live trace u use its chosen menu S(u) in pinnedTotal.
Let Rᵢ(s,x) be the physical row before dividing the first row by
257/256. Write G(u,o) = orderedCount(n,o) (g(f)/2048)^h for final
flag f, center count n and length h. The simultaneous claim is

    Σ_{u,o} F(u,o) pinnedTotal(S(u),c,u,I,o)
      ≤ Σ_{u,o} F(u,o) G(u,o) ∏ᵢ Rᵢ(sᵢ,sᵢ₊₁).

Restrict both sums to the required initial size and live indices.
Point indicators imply pinnedTests_iff. Equivalently keep F symbolic
as a continuation on prefixes. All sums below are finite. A test only
multiplies a complete path weight. It cannot be used to condition the
next fair word. Keep u fixed through extraction if the menu reads future
states, and prove the same uniform statement for arbitrary u. There is
no maximum over incompatible menus inside a row.

## 1. From actual draws to prescriptions

For one accepted column tag, expose the ordered roster and expand the
ordinary bill on original tickets by forcedPlain. Keep its actual changed
recipe. For each occupied marker choose one witness deterministically.
For the two visits keep separate choices even if both hold. For every
center run write its first divergence or survival. Give extra arrivals
ordered positions, weighting each date by 1/m! so restoring the orders
has total weight one. Distinguish the compulsory token. Keep terminal
center order canonical. The guard list order was already fixed by the
roster, so it incurs no additional multiplicity.

Group by *all* of these discrete choices before dropping negative tests.
At fixed choices the remaining positive events are endpoint and bit
prescriptions. A word interval from x at date v to y at s contributes

    T = #{0 ≤ r < 2^(s−v) | 2^(s−v)x+r ≡ y mod 2049} / 2^(s−v).

Use the uniform average over nonowner starts for a fresh label. On
each label consecutive intervals use disjoint bits, and each prescribed
run bit is outside these intervals. This proves the product upper bound
by counting words. At 45 the selected labels are excluded by forestAway.
Other labels can pay bit 44 as part of T. No test on an unselected
terminal column is retained. Within each block distinct token labels
and the common target rank word yield a single joint mask law, with
independence across blocks by disjoint vector coordinates. This requires
the concrete support and reconstruction facts listed below.

## 2. Eliminate labels without conditioning on the future

Write B=2048. At a released root expand BT into min(BT,1) and its
excess. The excess is the prescribed δ for a reachable short edge.
Each label has only one last record, and that record can donate only to
the next prescription. Thus an expansion subset gives a partial matching.
Fix it. Move post-first contacts within their block as in BandOrder,
crossing only different labels. For a prefix p let V(p) be the total
remaining label weight over genuine completions with this matching,
with head excesses pulled out. The invariant is

    V(p) ≤ ∏_{unprocessed y} b'(y),
    b'(y) = 1 for heads, otherwise b(y)/B.

At a leaf use V ≤ 1 by unique reconstruction. Unsupported prefixes
have V=0. At a head, only the already recorded predecessor label can
extend, with weight one. At a nonhead let L be the basic price, E the
common excluded labels, |E| ≥ d, and A the available exit surcharge.
For each extendible label take its fresh BT or capped root price, or
the capped released price plus its exit excess. Take zero on dead
extensions. The preceding record is determined by p, so no maximization
over suffixes can duplicate an exit. Base is ≤ L/q, zero on E, and the
sum of the exit excesses is ≤ A. Hence the outgoing mass is at most

    ((q−|E|)L/q + A)/B ≤ ((L−d)₊ + A)/B

since L ≥ q. If d ≥ q no label can extend, including heads, so suppress
all edges into that request. Multiply by the common suffix bound and
sum. This proves the invariant for every prefix even when the set of
live extensions depends on the entire future. It is a summation over
positive weights, with no division by any extension probability.

Sum the expansion by configurations. The required Lean interface
already exists in HistoryMatch, Histories.Prefix and Histories.bound.
Use Model.staged for the first root with the two donor inequalities in
[InteriorHistory §5](InteriorHistory2752.md). Preserve all first choices
until paying the first polynomial. Root matching and assignment order
are essential, as witnessed by [JointReleases](JointReleases2752.md).

## 3. Eliminate token names and histories

After the label bound the remaining input to a block consists of ordered
entering tokens, fresh runs, a mask, the local mode and outgoing counts.
Number survivors by inherited order, then append new survivors by date
and list index. This rule is reversible given the local choices and
initial I. No permutations of survivor names are summed. For each block
and fixed outgoing state x sum the local alternatives into Rᵢ(s,x).
The local majorant must be uniform in the inherited token identities.
For a continuation H on paths define

    K₁₁(p) = H(p),
    Kᵢ(p) = Σₓ Rᵢ(last p,x) Kᵢ₊₁(p ++ [x]).

Induct backwards. For each genuine extension use the same bound
Kᵢ₊₁ for its remaining mass, independent of who survived. Then sum over
local alternatives leading to x and apply the row majorant. At the first
block sum local near alternatives that have the same next code, including
code zero. A later alternative carries its code until it is consumed.
Group target turn branches only after the label estimate is uniform
in the target path. End with H=F times the guard price, summing the
accepted tags once. The displayed simultaneous inequality follows.
For a point test the recurrence collapses to a single product.

## What is actually missing

This induction removes enumeration conditional on four uniform claims.

* **Extraction.** Prove that on a fixed draw, equal monomials, local
  tokens, ordered labels and branch data recover the original summand.
  Forget predicates only after recording that data. The chosen menu,
  placement, and terminal roster must be consistent with the same draw.
* **Prefix geometry.** Prove the last-record and common excluded-set
  statements for all five roles, including the separate exit, ties and
  postponed contacts. This is the essential hypothesis of section 2.
* **Prices.** Instantiate the staged donor and first payment bounds for
  this layout and actual rates, including the suppressed endpoints.
* **Rows.** Transport the exact shared-word laws and branch weights into
  the proposed unrounded local rows. Verify the crossed side charges,
  zero cells, first mixture and table recurrence. See the measured
  [pilot](JointHistoryPilot2752.md). The first block can use the handoff
  once. The other local comparisons have no safe rounding reserve.

These are parametric proof obligations. The last two also require finite
arithmetic. The argument does not certify any of the four just from the
numerical pilots. Highest priority is the first two, particularly whether
the prefix determines all exclusions without reading later label choices.
