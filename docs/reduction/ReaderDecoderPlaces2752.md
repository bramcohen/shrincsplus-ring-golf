# R.12 — posterior decoding as an installed place test

Paper at f490388a8905af3ce8f8badea8637b0502dc5871. Constants and
projection indices measured by reading the named files. Calculations
are exact. This specializes the common catalog of #677, with a
different acceptance proof obligation.

## Pointwise decoder identity

Let f be usable, pair a node pair, and t the carry returning
Top.markFor pair p.2.2.2.val at place p, ignoring the other
arguments. Put B = BankHistory.acceptedAt f. For every word a,

    decoderP point2752 (quietScan t) f a
      = (pick (mark pair) a).bind
          (fun p => if held B p then some a.toFin else none).

This is pointwise. No sampling argument or further conditioning on
the message slot is needed.

First compare Draw2754P.check at any mask m with pick filtered by
membership in m.allowed. Use Payment.installed from R9aPaymentPlace2752,
equal to point2752 by the two point parameters and proof irrelevance.
Digest.good a and DigestP.good installed (DigestP.limbs a.toFin)
are definitionally the same predicate. The limit on both sides is
5713 · 75723, since 29 · 197 = 5713. Split on it. Failure makes
check false and pick none. On success let

    u = Uniform2752.Digest.layout ⟨a,ha⟩
    v = DigestP.layout installed ⟨a.toFin,ha⟩.

Payment.layout_eq gives v.1 = u.1.1. Also

    v.2.2.2.2.1 = u.2.

For the latter use Fin.ext. Both values reduce to

    ((x.2.1.val / base) · 33546 + x.2.2.2.val / p) % 75723

with x the limbs and base,p the parser constants. Indeed the
restricted parse in Uniform2752DigestLayout preserves the combined
quotient, and Uniform2754DrawPDigest.forward constructs it directly.
Both layouts take the first coordinate h of takeLow 75723 5713.
The former arrange puts j,h at the end and packet returns h. The
latter permute puts h,j at the end and order stores them in Aux
after route and ranks. No equality of the two position labels
or reconstruction of the rest of the ticket is required.

After the place rewrite the carry token is exactly mark pair u.1
by Signer.TopTokens.mark. Thus check is true iff pick returns some
place in m.allowed. In Uniform2752FinalPOuterDecoderP the strong
case uses postedMasked.m, whose allowed is exactly Census.keep of
the four failure fields. In the other usable case use
Uniform2754FinalPDraw.good. Search.bare has empty exclusions so
its allowed contains every place. The extra membership test uses
Wide.data.s, the very same Census.keep by Alias29ExternalWide.ofFailures.
On a successful pick apply Payment.read_pick to this membership
test. Hence both branches give the stated formula by screened,
numberOf and held. The unusable branch is outside the claim.

## The actual pair and the common mask

Use the row conventions of #667 with ordinary table h, seed S and
raw table r. Put z = shift S h and f = rowDecisions at h,S. The
carry used by InstalledPosterior.kernel is carryOfTop r z. By
carry_shift replace z by h. Unfold carryOfTop and carryAt and apply
clean_normalized. The resulting pair is memberScan with fallback
(0,0), precisely the signing pair of scanInput on the lifted member.
This includes scan failure. The lifted member must still read h.

For equal refined tags the failure fields are common. Indeed
spliceMsg z dummy is the same tag table and message splicing
preserves decisions as in #667. Set the accepted field of the
ordered data to B at each such member. Together with the salt and
game alignment in posteriorStart this gives matched_lookup: at
each message coordinate substitute the displayed decoder identity
with a = h(msg salt message), using messages to evaluate the
extension. The resulting function is exactly Signing.digest.
Here matched_lookup denotes the equality proved by the argument
of NonceMatchedOpening, applied to this data instead of requiring
its literal winnerOrdered type.

Use C_b from #677. Equal posterior lookups now imply equal replies
and equal ticket additions by the last section of #677. Thus this
choice discharges the sign comparison and the grant input to #668
under the common tag and member identities. It does not require
B to equal Wins or orderedCache.active.

## Exact remaining check at the issued-evidence interface

The acceptance proof in #677 applied to masks between the union of
Wins and the active set. Do **not** assume that inclusion for B.
Instead specialize NoncePrefixIssued to the actual new draw with
table C_b and mask B. At each sign in its proof, after constructing
reach and Match, use winnerOf reach.fit reach.out to obtain index
i < 2^25, the wire salt, winning pick and Earlier. The opening
equation used in IssuedEvidence is equivalent here to

1. B holds at w.place m y.
2. For every k < i and p with picked w m pair k = some p, B p fails.

For sufficiency repeat Reached.prefixOpening with these two local
facts replacing the two uses of PrefixMask. Match.cells supplies
the cells through i. The final pack equation follows from #677.

For necessity, at i the line coordinate is the wire salt and
the answer is the second component of issuedKey, by the keyEq
calculation of Reached.prefixOpening. A nonempty opening with
this key forces its digest cell to be present by definition of
opening. Match.cells and the winning pick therefore imply 1.
No earlier index can have that same line coordinate. Otherwise
the ordinary word at that coordinate gives the identical pick
by the message equality used in Match.cells. This puts the
winner place in Before as well as Wins, contradicting #677's
active PrefixMask, which holds for the source independently of
the installed acceptance predicate. If any earlier digest cell
were present, take the least such index. In Alias29ColumnTabs.ewalk
the initially empty cache contains only earlier failed coordinates
until this index, by induction. The first present cell could not
have been cached, since every earlier visit to it would also have
been present. The walk would therefore return its earlier salt,
a contradiction. Apply Match.cells again to get 2.

In particular this route only needs these tests on the signs
bound by IssuedEvidence of the new draw. Requiring them for every
abstract Reached witness would be stronger.

## What the two tests mean on the shifted table

Expand decisions with C = paidBase and table z, not h. Write
T,S',D',O for the W predicates of Ut₀, Us₀, Ub₀, Uo₀ respectively,
at the corresponding projections of a place p. By mem_field_top,
mem_field_suffix, mem_field_branch and mem_leafField,

    B p ↔ ¬T ∧ ¬S' ∧ ¬D' ∧ ¬O.

The leaf failure is actually (¬D' ∧ ¬S' ∧ ¬T) ∧ O. Simplifying
inside the conjunction excluding the other three failures gives
the formula. UpperRow.W is enabled **and** a zero on the whole
current block at the selected tag and carry, by Step.row. It is
not the negation of a successful cylinder. OwnerRow.W is failure
of exitOne at Uo₀.t and Uo₀.nb, including the default carry if
rec0 is absent. Thus 1 needs three exclusions of completed zeros
and a positive owner exit. For 2 any of the three completed zeros
or failure of the owner exit suffices. One need not recover a
specific failed stage from an earlier bitmap skip.

The two installed tests are gaps. In particular the shared catalog
does not imply either comparison of the shifted paid calls with the
actual trial. Integration of the modified DirectData and the other
suppliers of #677 remains necessary.
