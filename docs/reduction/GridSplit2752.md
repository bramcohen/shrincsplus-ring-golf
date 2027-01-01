# Free words on the same physical carrier

This is a refinement argument for GridRun2752, row 1.1.1.13.9.2.
Keep the actual spare and table of SignLogInstalledGridCarrier2752
at a2bd37aba. We can check the free-word law without equating
separately chosen completions or assuming that the physical domain
contains every free cell. There is no change to the program or bill.

## The split

Use the Sampling namespace and the same opens as the carrier file.

    theorem splitWords (D F : Finset Query) :
        ∃ e : Tables D × WordMap F ≃
              (Tables (D \ F) × WordMap (D ∩ F)) × WordMap F,
          ∀ z w, (e (z,w)).2 = (swapCells z w).2

Take a table z on D and the decoded word w on F. Let A = D ∖ F,
B = D ∩ F and C = F ∖ D. Set the three output coordinates to
z on A, w on B and v on F, where v reads z on B and w on C.
For the inverse, at an input in D branch on membership in F.
Read v for membership and the A-coordinate otherwise. At an input
in F branch on membership in D. Read the B-coordinate for membership
and v otherwise. The first composite on D returns z in both cases,
and on F returns w in both cases. The reverse composite fixes A
because A misses F, fixes B because B lies in D, and recovers v
on each of B and C. Function extensionality and proof irrelevance
for the subset witnesses complete the two inverse equalities.
This works unchanged for empty intersections and either empty set.

For a fixed member and column use F = P.cells i j u and apply
splitWords after P.decode i j u. Retain the quotient index r
from decode. Use the common link inverse once, before introducing
the column. Thus the exterior is (u,r,z restricted to A,w restricted
to B), and the two remaining coordinates are v and the original
suffix d. This is an equivalence by the previous paragraph, the
two inverse laws of decode and the inverse laws of link. In
particular one can use the following counting statement in Mathlib.

    theorem sumRefinement {X E W S : Type}
        [Fintype X] [Fintype E] [Fintype W] [Fintype S]
        (e : X ≃ E × W × S) (f : W → S → ℚ) :
        (∑ x, f (e x).2.1 (e x).2.2) =
          (Fintype.card E : ℚ) * ∑ w, ∑ d, f w d

Use the sum equivalence e, expand both product sums and sum the
constant inner total over E. Apply this separately for each fixed
member, since F may depend on that member. For any fixed exterior
use a singleton for E. For a union of exteriors having the same
F, words and suffix domain, weight each by its original multiplicity
and sum the equalities. A filter depending on v or d cannot be
moved to E by this argument.

## Interface checks

The output gate is fullGate of the member gate with v. This gives
Place by its field. At a query in D the completed word is z on B
and the member table on A, exactly completeAt. The fallback on
unusable rows is unchanged. Coins come from the original member
and the schedule function uses layer, tree, labels, families and
key, unchanged by the fill. Its values may still depend on d.
For an actual FF class verify that its entire specification is
constant on this fibre before applying sumRefinement. In particular
do not fix an exterior that already contains d. Separate columns
use different bijections of the same carrier and do not acquire
independent spares. If F is a single shared cell in D, two columns
with the same F both read that same z cell, so a joint independent
law would already fail for two distinct requested values.

This verifies the split and finite multiplicity parts only. It
assumes the template, its eligibility test and the actual source
and coin identifications. It leaves the physical construction, room,
and the applicable class invariance proofs in §4.7 open.
