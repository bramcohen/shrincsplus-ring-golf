# Input comparisons for sections 2.1, 2.4 and 2.5

## Three words per row-two entry

Use the exact `Row2.Lane` of SignRingCopy.lean, namely 0, 8 and 16.
The stride includes bytes at +24, but no fourth word occurs in
SameLabels. For a fixed d and two starts s,t suppose, for each
i < 8·2^d, that the two ordinaryNode values at Row2.dst .labels i
have equal projectTriple after conversion by asTriple and that both
high words are below two. Then SameLabels d s t holds.

Indeed apply limbsUnique to each node in Uniform2752NonceCanonical.
Rewrite by the projection equality between the two applications.
This gives node equality, hence equality of each named component.
Unfold ordinaryNode and MenuChain.load and split Lane into its three
cases. For zero offset simplify addition by zero. The other two
component equalities are already the required memory equalities.
This reverses copyWords in SignLogRingReadCopy2752 at exactly the
addresses it uses. Without the high bound, triples (0,0,0) and
(0,0,2) project equally while their third words differ.

At a decoded menu step one need not compare the spare part of the
hash reply. For words a,b with Count.project a = Count.project b,
decodeTriple identifies the projections of unpack a and unpack b.
The high word of either unpack is a residue modulo 131 shifted
right seven bits, hence at most one. Apply limbsUnique as before.
Equivalently use decode131 and the definition of Menu.label. This
gives equality of the decoded triples only. A transition reading
an unprojected hash word elsewhere needs its own agreement argument.

## Two installed secrets on the same ordinary data

Let E,F be two reader gates, with Attached and Keeps at ordinary
seed S and ordinary table h and with Bank.book contained in D.
The keys and installed tables may differ. Then

    physicalZeros sk H p = physicalZeros sk' H' p.

Apply actualZeros twice. Expand Physical.siteZeros and use the
quarter equation of each attachment. Both sides become ordinaryZeros
S h p. The proof uses the same seed and hash parameters on the
two sides, not equality of their secret keys. In ReturnChoice.Source.Fits
the attachments are at signing menus built from the same source.
Check the seed and hash parameters by projection of Fits on each side.

For use beyond the locator projection, repeat the proof of actualZeros
before its last projection. For each gate, seed_congr with readSeed and
labels_eq with readDeep identify the entire deep function U at the
installed and ordinary tables. Compose these equalities through the
common ordinary function. Apply rowNodes to obtain the same canonical
node at every row-two site. If both front ends have the copiedLabel
and AllRows conclusion at the same height, then each indexed node is
that canonical node. The needed site range follows from d ≤ 6,
8·2^d ≤ 512 < 2049. At row 2 the width is min(2^(d+3),2049) =
8·2^d. This is sufficient for the three-word comparison above. The
copy calculation on a potentially rejecting right trial still needs a
version of RowRead.params independent of Retained.

The normalized pair uses firstHash, whereas Fits describes H itself.
One must transport these deep answers through the change at the
message index. Use firstHash_off separately at each seed and deep
query after proving the tags differ from three. Do not apply
actualZeros to a modified table without a new Keeps proof.

## Remaining input design

Use an ordinary input record containing raw coefficients, the upper
chain schedule, the deep function and the non-menu responses at the
given owner place. The schedule is computed before placement as in
ReaderPhysicalPlaces2752, using one value per class and the coefficient
groups. No fields from the final menu may occur in that definition.
To avoid choosing an upper carry in the absence of success, admit
each successful upper prefix whose builder and offer requests have
the prescribed replies. The carry comes from that prefix. For two
such prefixes, induct over the three upper transitions. At the
first layer use a common boot target and at the subsequent layers
use the previous equal outputs. The precise comparison interface
is selectedAcross in ReaderInstalledSelectedResult2752. It needs
the selected base and chosen paths on each side and SameCells at
the chosen endpoints. Equality of secret inputs is unavailable.
Identifying the nine source words by tracing each LeafMark turn to
a scheduled query and comparing the selected cells remains open.

The ordinary non-menu data should be restricted to packets needed
at this place, since two draws are compared away from another leaf.
For each direct query, require both recorded and fixed in the
constructor before installation. Check disjointness from movable
chain cells using cls = none. Check disjointness from the quarter
and middle families by the low byte case split in DirectGate.read.
This supplies a route to preserving the answers but does not by
itself justify a change to the population law. The record and the
free complement must still partition the same ordinary tables.

For a common active source the two installed trials need a bridge
from the chosen witness to each actual execution. ReplayLive alone
holds on the chosen support. Use the witness as the successful
reference, proving its next demand is present in its final history.
Induct forward on this reference under the second trial's replies.
This variant uses only the reference support, since there is no
second successful history yet. It must prove that no earlier retry
or decision change is possible. The successful-pair comparison in
ReaderPhysicalSupport2752 instead has two final histories and uses
their intersection. Confusing these orientations would assume the
right success that ShotTransfer is meant to produce.
