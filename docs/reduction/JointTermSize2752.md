# Extracting histories without duplicating labelled summands

The key is to apply Histories.unique to **records**, with draws
inside a separate fiber sum. Applying it to draws would be false as
soon as an unused coordinate varies.

## Two injections with different domains

Fix case, trace, initial labels, tag and offsets. Also fix target owner
and ordinary turns, the actual masks, the near age and outcome, and the
unlabelled token data of InteriorHistory §1. This includes ordered
extra positions on each date and the token end dates. These are outer
summation indices, with no extra outer index for a first monomial.

Use a finite disjoint union of occurrence types. At j tag each large
arc by the whole large set and arc, and each small marker by the large
set, tuple position and marker. An empty large set is recovered as
empty if no large occurrences appear. At t≠j use the slot plus a D,
O, early grid key or late age and coordinate. Use the union of the
finite forests for the two sides as the ambient late domain. Extras
have date and ordered position, guards have ordered position. The
last two are unrooted. Sort first occurrences by date then a fixed
tie order, independent of the small tuple's permutation.

The ordinary active roots I omit j's unit, free slots and resolved
slots, and include the first polynomial as root j. This status is
fixed by the mask and near outcome. In each slot expand slotExact
back to OrdTerm. A D and an O are distinct choices even if both
visits hold. Each early support occurs once, with the sum of all
represented coefficients already in earlyCoeff. Late terms are
Finsets in an image, so equal unions have already been merged.
An empty support cannot confuse .unit with .earlyPoly ∅ because
the former requires an inactive ordinary slot and the latter an
active one. The time cut 36 separates early and late. For firstMass
use firstExact on the changed draw and smallPins to transport its
total, then expand on the original tapes with that fixed recipe.
A triple has only the empty small tuple. Otherwise the position tags
recover the full ordered tuple and length by projection. Thus the
term vector recovers every monomial, including its coefficient,
with no sorting divisor for the small tuple.

For each contributing original draw and roster use forcedPlain.
Choose the least witness at each required site, using the index types
of FullIndex and Needs. Existence follows from membership for the
large arcs on the changed draw and markerPins, smallSeen for small
positions, and the visit and support tests of slotMass. At the
unique retained endpoint the predicate agrees with endpoint on the
changed draw by markerPins and unchanged target turns. Thus the
chosen label is the one in placed by uniqueness of the least label.
Delete it from extras only in the arriving case. Record ordered
extras and the ordered guard names. Replicate by all orders of each
date's extras, weighting by the reciprocal of its factorial. There
are exactly that many orders before taking the reciprocal, by
permuting a fixed enumeration of the finite set. No additional
guard divisor belongs in forcedDraw.

For the **first injection**, fix the original draw. Equal terms and
names imply equal replicated summands. Indeed the surviving tokens
give exactly the terminal center set. Its Finset.toList is a function
of that set. The guard names give the other list. By recordsUnique
the embedding f is fixed. With the same tag, putCols gives exactly
the same changed draw and hence the same placement, menu and recipe.
The recovered slot choices, small tuple and ordered extras finish
the reconstruction. No auxiliary choice of a proof or of a guard
witness is counted. This argument does not require that placement
be constant over the fiber of original draws.

For the **second injection**, take Ω to be the image consisting of
the term vector and the assignment on present sites. Use a fixed
fallback outside present, available since q≥4. Equivalently store
total assignments normalized this way. The needed statement is

    ∀ x ∈ W, ∀ y ∈ W, (plan x).terms = (plan y).terms →
      (∀ j ∈ (plan x).present, label x j = label y j) → x = y.

The two present sets are identical because they are the union of the
terms and the fixed extras and guards. Function extensionality with
the fallback gives the claim. At this level the predecessor, last
exit and source depend only on the record and the fixed outer data.
They must be computed by replay, without a choice of representative
draw. In particular keep a separate exit distinct from survival.

For a fixed record the first injection bounds the multiplicity at
each draw by one. Hence after interchanging finite sums its inner
sum is bounded by the measure of the positive prescriptions, times
the recorded coefficient and order factors. Only here drop the
least-label, menu selection and unselected-column tests. The same
draw can then belong to several relaxed events without invalidating
the inequality. This proves the uniqueness step conditional on the
run extraction and endpoint semantics. It does not yet derive the
interval product for that relaxed measure.

## Late size audit

The actual support of one late term injects into Fin q by
FrameOf.injectiveMarks on the chosen witnesses. Age is at most 7
and (age,coordinate) is the subtype projection. Thus the support
has at most q elements. The unlabelled polynomial itself can have
much larger terms. A uniform four-witness field fails already at
slot 41 by lateFive.

For the exact syntactic maximum, project all marks at the final
depth. By induction each tree term contains precisely one mark
on each exterior boundary. A half either selects the parent's
outer singleton, missing the midpoint, or recurses, supplying one
midpoint mark. The two child intervals meet only at that midpoint.
Their selected sets share a mark iff both supply it at equal age,
since at fixed age the projected coordinate is injective. Thus add
the two cardinalities and subtract that indicator. For fixed exterior
ages the extrema of each child suffice since any two child terms
can be joined. Deduplication of unions does not affect extrema.

Run python3 -I -B docs/reduction/scripts/JointTermSize2752.py.
The SHA256 covers stdout. For slots 43 down to 36 the respective
maxima are 1, 3, 6, 12, 24, 48, 96, 192, using the special singleton
at 43. Keeping the dependent occurrence type avoids allocating a
192-entry tuple or enumerating the forest.
