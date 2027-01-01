# A producer for start identification before the population spec (R.12)

ReaderWinnerOpening2752 (#568) correctly refutes automatic identification
for arbitrary d. Use the following producer before constructing S. No
modification to installedGate, winnerData or to the decoder is involved.

Let e(t) be the fresh row of member t. In the lifted construction it is
the first projection of stripPrefix applied to liftedPerm2752 t.val.
By liftedPerm2752_row this equals matchedPerm2752 applied to the first
projection of stripPrefix t.val. Therefore for every fresh observation
function H : Rows T a D R' → Starts × DigTab,

    H (e t) = obsHead_of_perm F T a D R' fresh' same' H
                (stripPrefix T a D Q R' t.val).1.

It is essential to project after transport, and to keep the reserved
prefix out of H. For any map e to fresh rows take H, the full posterior
salt words A and the desired signing game G on these rows. Form
posteriorData d e H A G by updating only (d.row t).signing.game to
G (e t) and signing.salt m to

    writeStart (A (e t) m) ((H (e t)).1 m).

By Alias29ColumnSaltSwap.start_write these words have exactly the target
starts. Moreover whenever (H r).1 = starts (A r), the words equal the
full A r, by writeNat. Indeed at s = start a the new
natural value is (a.toNat / 2^92) * 2^92 + a.toNat % 2^92, which is
a.toNat by division with remainder. BitVec.toNat is injective. The
two abstract laws write_back and start_write alone would allow toggling
a hidden bit on each write, so the explicit formula matters. In particular
choose H r = (starts (A r), digest r) when generating the posterior head.
This avoids any replacement of decoded entropy. For a separately given
H with mismatched starts, writeStart does change the full words. Do not
infer preservation of hfix, the decoder law or a joint distribution in
that case. No existing population spec is updated here.

Write d' for this producer and O d = orderedData d (offerInputs input f).
Since d'.row and d.row have the same seed pointwise, orderedTable,
ordinaryVector, orderedCache and the ordered quarter predicate agree
definitionally. Thus O d = d implies O d' = d' by orderedData_eq.
Without that premise simply order the producer before building the
spec. For W = winnerOrdered input d' f hb Q, directRows W hb t projects
the updated salt and game by the update sequence in #568. Hence

    starts (directRows W hb t).signing.salt = (H (e t)).1
    (directRows W hb t).signing.game = G (e t).

If the signing digest at the supplied menu and hash is also (H (e t)).2,
congruence gives opening equality for every message with configuration
config (G (e t)). This last premise is independent. The construction
does not show agreement of winners with posterior digests, common
actions, balance, coverage, sampling or the decoder marginal.
