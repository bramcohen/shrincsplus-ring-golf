# R.14.1 L6 — the installed middle overwrites both reply fields

Paper for #556, source observations measured at 7eb999adb9. The
one/two obstruction of #569 concerns an unnecessarily strong target.
Both fields can be set to constant zero for this part of the construction.
Even arbitrary changes in their values cancel at the installed middle.

## Where the parameters enter

ConcretePopulationSpec.rows uses directRows S.d. There is no distinguished
pair of functions in the spec. In the winnerOrdered specialization,
offerInputs overrides start and higher, preserving the supplied one and
two. Ordered.cache installs them as readOne and readPair. They supply
the second component of singles and pairs in Examined.raw, via
ReaderPhysicalSupplier2752 and Uniform2752ReaderCandidates. The actual
installed reply is chosen later in ReaderInstalledMiddle2752.

Fix equal structural fields success, labels, chosen, unary and binary
across the two caches. Compare dependent indices after identifying
labels by substitution. Then active (success and nodup), live, valid,
selected, value, excluded and source agree definitionally after rewriting.
So do extraRecorded and Cache.hidden for fixed hide. Cache.install
still has a possibly different visits field. Compare its effect, not
the record.

For each ring r erase the last word by mapping Prod.fst over the raw
candidate list. For kind none both lists are empty. For unary the
result is the ordered list of singleton sources indexed by unary.
For half the selected tests agree and the list is empty or the same
ordered list of two-source lists indexed by binary. This is list
equality including repetitions, by List.map_map. All noncandidate
fields of visits.data agree too, by middleData.

## Overlay step

For a source list L the predicate B(L) is L.map srcVal = ops r.
MData.Match ignores the old reply. Thus after painting the list is
exactly the common erased list mapped by

    L ↦ (L, if B(L) then h (ringQuery r) else 0).

On the shifted side replace h by g. A false test gives equal words.
A true test on any member gives Presc by taking its preimage, hence
MiddleVisit by paintVisit (the nonempty cases above give the kind).
Apply readMiddle from Uniform2752NonceActiveRead to the old attached
gate with hb and the auxiliary completion H of #574. It gives
H (ringQuery r) = h (ringQuery r). On free cells H = g. Off free,
Bank.included and hb give domain membership, so ordinary overlay gives
g = h. In fact such a matched query cannot be free. Otherwise take
H equal to G.T except there, and put h q + 1 there. Keeps still holds
and readMiddle contradicts that choice by bit-vector cancellation.

Consequently Menu.M agrees extensionally, including painted replies,
word and pick (for the same hidden predicate). The raw cache reply
functions need no hypothesis. In ReaderInstalledOrdinary2752 the
visits data enter the ordinary families through M. The other use in
the separation proof is proof irrelevant. The fixed and mask obligations
in ConcretePopulationSpec do not compare raw caches. This proves the
reply-field part of that comparison even for the changing function
in #569. It leaves structural agreement, hide and other menu inputs,
kernel decisions and the transport of live rows as separate obligations.
