# R.12.2 — the exact sign test on winner rows

Source comparison at f490388a8905af3ce8f8badea8637b0502dc5871.
All counts and index ranges are exact from the named definitions.
This specializes NonceDeskPresence2752 and the grant part of #668.
The concrete comparison between different sources remains a gap.

## No within-source uniqueness premise

Use d₀ = winnerData input d f hb Q, F₀ = offerInputs input f,
D₀ = orderedData d₀ F₀ and W = withReachedCatalogBy D₀ hb Q
paidReceipt, exactly winnerOrdered. Fix any member t and put
s = issuedSource W hb Q t. Define the relation

    R(t,q,z) := ∃ w n, s.Reached D w n z ∧ issuedKey w n z = q.

Here n is a message. It need not be the message at which the paid
desk is queried. For every q and z,

    (W.catalog t q).bind (fun row => row.pack q) = some z
        ↔ R(t,q,z).

Forward, split on the table entry. At a hit apply reachedHitBy,
using catalogOn_reached or the definition and issuedSource_unchangedBy.
The supplied witness has an output y and receipt r matching the
selected row. Receipt.Matches.project gives some y at the same
bind. Injectivity gives y = z.

Backward, substitute the witnessed key. In the Reached hypothesis
rewrite issuedSource_unchangedBy to the source of D₀. Use exactly
the specialization from Uniform2752NoncePrefixIssued,

    start : ReachedStart d₀ F₀ hb Q t
      := reachedStart_offer input d₀ F₀ hb Q t.

The start field of offerInputs is supplied by withCarry and the
same offerCarry. Apply (orderedCatalog d₀ F₀ hb Q t start reach).pack.
The rows of directRows W at t are W.catalog t, giving the left side.
This use of orderedCatalog needs no comparison of different sources.

Thus R is single-valued in z. Moreover R implies the full receipt
existence for paidReceipt by Reached.producePaid. Dropping the
receipt witness gives the converse. In particular every Candidate
of receiptAt at its installed opening is the actual successful
output, and UniqueAt Candidate holds even if several different
witnesses or stored rows are possible. This discharges the uniqueness
premise of pair_of_signTest for this specialization.

## An equivalent test using just positive outputs

For each reached paid sign occurrence i at message m write oᵢ for
receiptAt.installed, and define

    Hit(i,z) := ∃ q, oᵢ = some q ∧ R(tᵢ,q,z).

Use ordinaryReply and the preceding identity to obtain payload =
some z iff Hit(i,z), also when oᵢ is none. The following transport
is **equivalent** to SignTest. For every ordered pair of Signs
occurrences at the same tag, entries, message and posterior lookup,

    Hit(i,z) → Hit(j,z)   for every z.

Necessity follows by applying sign uniqueness. For sufficiency, if
either output is some use transport from that side. If neither is
some the outputs coincide. This includes mixed presence as a real
test. Comparing only pairs of successful receipts would lose it.
In applying the implication one may change the trial, receipt and
witness message, and even the installed key. No receipt data needs
to be chosen consistently across the pair.

## Recovering the grant contributed by a hit

For Hit(i,z) let q witness it and u be the wire salt of z. From
issuedKey at the witness message, q.1 = u. From the **current**
installed opening, q.2 = (hᵢ (msg u m)).toFin. Indeed unfold
Alias29ColumnSync.opening. A successful bind has an entry of the
installed Signing.digest at that salt. Both the pick and held
tests must pass and the returned value is the word's toFin.
Hence the grant added to the current history is the place-ticket
pair Draw2754P.read point2752 q.2. This conclusion uses no equality
between the two messages. A failed output adds no grant.

One sufficient joint test is to transport Hit with the same z and
the same place-ticket pair. The prefix condition of #668 suffices
for the second equality after transporting z. The following weaker
test only compares grant consequences.

## Comparing primitive grants instead of tickets

For each place fix its profile k and the common cap A. For a
history define C(j,i,e) to mean ∃ n, Grant k a A n j i e, using
the inclusion of its installed ticket set as a. For each ticket
use the primitive mate locations and degrees for j ≤ 45 and the
leaf location and degree at row 45, exactly as in the two
existentials of ReaderGrantClosure2752. These are 46 mate tests
and one leaf test per ticket by counting the row indices. They
depend only on the ticket and k by Alias29ExternalEvent.tapes and
Uniform2752DescentCover.mateDeg and leafDeg.

C is the least set containing those primitives and closed under
lowering a positive degree by one and joining the two children at
degree zero into the parent at A j for j < 45. The primitives
appear at round one. Grant persists by the old-round disjunct,
so for a join first raise both witnesses to the larger round and
then apply the join disjunct. Lowering uses the next round directly.
For minimality induct on the witnessing round, using the five
disjuncts of Grant. This also proves that enlarging the ticket
set preserves C despite the change of its indexing subtype.

Consequently C on one side is contained in C on the other iff each
primitive on the first side belongs to the second closure. For
each ordered pair of matching sign occurrences with a hit, after
transporting z require just that every primitive of the first
new ticket belongs to the other history's closure **after** adding
its successful issue, at the first ticket's place. The other side
may already have the required grants. This check is necessary and
sufficient for equality of the two updated closures when the
previous closures agree and both directions are checked.

For two reached fresh histories with equal entries, pair events by
position, starting with the oldest. The suffix of the annotated
list strictly after an issue is the annotated history immediately
before that sign. This follows by the path induction of #668,
retaining the prior tail at each cons. Thus the two occurrences
agree on every field of the sign key, including the lookup stored
in that entry. Reads and failed signs leave tickets unchanged.
Induction using the preceding check gives closure equality at
every place. This suffices for available and grantHide because
both quantify existentially over rounds. It need not give equality
at a fixed round. Apply the pinned menu comparison of #668 with
this replacement at its two uses of the ticket sets.

This leaves positive-output transport and the new primitive checks
on actual paired occurrences. It does not establish them by
within-source uniqueness. Equality of replies on already successful
pairs alone would prove neither transport nor release agreement.
