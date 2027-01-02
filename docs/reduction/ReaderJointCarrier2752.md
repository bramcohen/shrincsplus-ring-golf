# One synthetic state for the two owner-start predicates

This note transcribes the joint-start construction of ReaderOwnerExit2752
in PR #679. It is the owner-carrier input to the R.13.2.2 winner test.

## Boot and dispatch evidence

Construct a counted fixed boot with the statement

    ∀ input, ∃ v, FixedBoot input v ∧ LogCap.HasCounts v.

Run Counts.run exactly as fixedBoot at PC 4332, using initialZero
on [0x10000, 0x40000). Its Done.pc gives the entry to Narrow.run
at PC 4372. At the output v, allCounts.from_rows takes those two
Done records and a reflexive memory frame. The width-54 table
for FixedBoot follows from row.tables using the two counted DP
witnesses, then HalfDecode.from_counts. An address at least
0x40000 is at least 163440, so Narrow.Done.frame followed by the
Counts.Done.frame preserves the original high memory.

Refine seekInstalled by keeping FreshCounters and the installed
join headers for its own result. Use the dispatchInstalled call
already present in that proof. The full run from its selection
state has length and charge height.total + 390. With that run
and the selection state's PC, stack and depth fields,
Counters.dispatchFacts gives the count and headers. Obtain the
zero pad from Counters.dispatchPad on the same Dispatched
record. Project out these extra conclusions for existing callers
of seekInstalled.

Likewise refine Synthetic.seek with the counters, headers and
the zero label words on [0x44000, 0x48000). Apply KeptCopy.labels
on the same dispatch, then wipeZero for the state wipe x, to
obtain the latter field. The existing InstalledCut and
SearchStart are still supplied by that same dispatch.

## Form both predicates from that one dispatch

Choose v from fixedBootWithCounts. Choose the dummy digest for p,
then use this v and digest for FixedBoot.clear at salt zero and
target c.val. Its strengthened Synthetic.seek returns b and all
the fields from the preceding section. The start state S is
(ownerStart v 0 digest p c.val).setPC 0x69cc.

For each CountCell its address lies in [0x10000, 0x40000).
Use the same frame argument as normTable for S versus v:
the installation's three writes and the pay state's six writes
are below the interval, and attached_frame' excludes the
remaining explicit write addresses. Use allCounts.preserve.
Then use SearchStart.storage on that interval, exactly as in
NonceIsolatedStart, and allCounts.preserve again to obtain the
all-counts property of b.

The existing jointIsolatedStart proof now yields PostSeek from
these same inputs. For LocalSeek, the start, target and count
fields are supplied already. The normalized FieldsAt.digitAt
at Fin 4 index 0 gives S at address 4328 as the machine word for
p.1.val. SearchStart.ready.fields transfers it to b and the
leaf bound shows that conversion to the natural number is
exact. The position field is Keys.pos p, which equals
Packets.pos p by expanding their radix sums. For the zero
labels use the same three-lane proof as localStart, with the
retained zero range from the strengthened seek. This completes
both predicates for exactly b.

Choose focusedEntry from this joint existence statement and
project its two specifications. In the ordered cache take
this focusedEntry at a carry below newCT 0, and the old
ownerStartAt at other Fin (2^64) carries. The below-bound arm
has LocalSeek from the joint specification and High from
PostSeek. The other arm uses ownerStartAt_spec. Use the same
function in withCarry, PointOffers and the two congruence
proofs. This preserves equality of starts at equal carries.
The old independent owner's word-5120 conclusion is not used
by any of these consumers, so the new function only claims
LocalSeek and High.

## Focused reads after both normalizations and the message splice

Let h be the extension of an ordinary table B, let S be the pinned
seed, let raw be its raw ticket, and let Y be spliceMsg applied to
normalizedShift raw S B. Compare the ordered focused hash at
ordinaryZeros S h p with the hash used by paidBase, namely
Owner.extend p (focus E p (fun j => Y (leaf.block p j))).

A classified chain query has no row because it lies in G2752.
For any existing row, canonical upper normalization therefore
fixes the value after the quarter shift. The row also excludes
the message table by row_off_msg. Consequently Y at any row
coordinate is exactly the quarter-shifted B there. This applies
to the owner block, including its canonical quarter coordinates.

The deep zeros in the quarter permutation equal ordinaryZeros
S h. Use labels_eq between the two extensions of B and mask B.
The nonseed, nonout query in that lemma is deepQuery at the
corresponding location and generated operands, belongs to the
domain by Bank.included, and is fixed by mask_deep_query.
After identifying U, the two definitions use the same locator.

At each allowed query, establish row2752 q = some (.leaf p)
and E p q. A public query supplies the row and its Direct low
byte excludes a quarter. For a dependency split at t.val < 2
and at k. For the early join the row is zero, and for both unary
forms the degree is 6 minus k.val, below 7. Their position is
widen (packed p), so ringRowAt gives their owner row. A quarter
packet has row one and degree seven, so ring_inj excludes them
from the quarter set. These cases satisfy lowAt. The remaining
dependency is the canonical quarter packet at cell o h i, whose
row follows from ringRowAt and whose index witnesses E. All
allowed cases have q.1 = 0 and so belong to the domain.

Use this domain coordinate and the row equality as the actual
leaf index, with leaf.block projecting to the original coordinate.
Owner.on_row and E therefore give Y at q. For public and low
queries focusedSame gives h q, and phiShift_off_quarter fixes the
table there. For a canonical quarter focusedQuarter gives h at
the actual packet with ordinaryZeros, which agrees with Y at the
canonical one by phiShift_at_zero and the deep-zero equality.
This proves equality on allowed queries only.

## Replay a positive ordered owner observation

Fix the paid table Y from the preceding section and
c = ownerCarry hb (paidBase hb input) p Y. Suppose the ordered
carry k has k.val = c.val and that the ordered observation
returns some snapshot at jointOwnerStartAt input p k. The
carry equality and c.isLt choose the focused arm of the joint
start. Fin.ext of the carry equality identifies its input
with c. The observation is therefore at the same machine
state as the paid owner exit.

Expand observed and apply checkedSome. Its witness i includes
At Ordered.zeroExit and, for every j ≤ i, an allowed proof
for each read before j. The focused-hash comparison provides
equality at those reads for the one snapshot chosen by Checked.
Apply at_iff to transfer At to the normalized paid owner
hash at the same state. The two zeroExit predicates are
definitionally equal, so i witnesses Owner.first at that hash.

The place components of Uo₀.t and Uo₀.nb are both p. Their
exitOne property reduces to this reflexive place equality and
the first predicate just proved. This gives ¬ Uo₀.W at p.
The positive observation and carry equality are the only
remaining hypotheses of this local step. Prior owner failures
require a different direction of comparison.

## Extension fields for the shared draw

The shared-draw adapter uses the stronger three word fields
of PaidOwnerWords_of_extension. The preceding owner calculation
already proves each field before applying Owner.on_row. At a
public or low owner query, the extension of Y is the quarter
shift evaluated on its row coordinate. The quarter shift fixes
that coordinate, yielding the extension of the ordinary table.
At a canonical quarter, the same row identity followed by
phiShift_at_zero yields the ordinary extension at the actual
quarter. Both source and destination quarter coordinates belong
to the domain through quarter_book. These three extension fields
also give the exact vector identity used for earlier owner
failures via PaidOwnerWords.vector.

Use the same spliced Y for CanonicalUpperTable. The endpoint
coordinates and the HT3 traversal block are in layoutDeep.fixed,
so fixed_off_msg shows the splice leaves each such entry alone.
A lower paid block coordinate is an actual row and row_off_msg
gives the same conclusion. Thus the earlier normalized endpoint
and Direct background block identities hold for spliced Y as
stated. This aligns the table used by both tests with the one
used to construct the enriched tag.

## Specialization to a seeded member and its selected tag

The lifted matching permutation preserves the raw field by
liftedPerm2752_raw, and stripPrefix preserves that projection by
definition. Therefore the raw input of movedRow u is the raw
ticket of u. MemberTab for the seeded member is the table of
that moved row. If the row proposes b, TagEvent identifies the
raw ticket, decoded seed and rowSpliced with the fields of
tagData b. Consequently its target is the normalized and spliced
table at the raw ticket and ordinary member table, using the
seed stored in the tag. The discarded dummy is the row's decoded
message assignment. All of the shared-draw word fields above
can be supplied after this one equality.

For the upper endpoint fields, the three treeNumber formulas
are bounded by treesL at their own layer. At HT2 the tree is
the top index below 412. At HT1 the tree is c + 512*d with
c < 512 and d < 412. At HT0 the tree is b + 1024*(c+512*d)
with b < 992 and the same suffix bound. These are exactly the
three bounds in the builder replay, and use only the place,
not a separate witness of reaching the builder. Use this to
instantiate normalizedSpliced_endpoint for each lower layer;
the HT3 endpoint uses tree zero and the column simplifies to
19 plus its slot.

## Assemble the coordinate record on the pinned population

For each seeded member t take its tag to be the proposal of
movedRow t, with the existing default tag only used to make the
function total. movedRow_proposal shows the default branch is
never used for a seeded member. Set Y t to the target of this
tag. Define the accepted set of a tag to be acceptedAt of the
paid decisions at its target. The mask field of PaidDrawCoordinates
then holds by definition.

Use seededPinnedData as the DirectData argument of sharedData.
The definition of issuedSource uses the original member's raw
ticket, its ordinary hash from the moved MemberTab, and the
seed of the row. Pinning supplies the decoded seed of movedRow t.
The ordered caches and the catalog replacement preserve that
field. So movedRow_selected_coordinates supplies the single
rewrite of Y t to normalizedSpliced at the exact raw ticket,
ordinary table, and issued seed.

After this rewrite, normalizedSpliced_top_word and
normalizedSpliced_lower_word give the endpoint fields of
CanonicalUpperTable. Apply the top and lower block lemmas with
the last projection of the actual RingBackground. For
PaidOwnerWords, apply paidOwnerWords_of_extension with the
public, low, and quarter word lemmas, using the same rewrite
and the same issued seed. The joint LocalSeek field is
focusedEntry_local, and PostSeek supplies High. Finally
offerInputs uses jointOwnerStartAt. At a carry with value c.val
its bound follows from c.isLt, so jointOwnerStartAt_of_lt and
Fin.ext give the requested shared start.

This supplies PaidDrawCoordinates without a coordinate premise.
The byte comparison at a shared issued key and the end-to-end
release remain in their own interfaces.

## Recover the ordinary nonmessage words at equal seeded tags

Equal seeded tags fix the seed and the physical spliced record.
By seeded_record_spliced this record is the quarter-shifted
ordinary table with the decoded message assignment spliced in.
Apply the common quarter involution to both sides. The existing
argument in ReaderSeededTagSplice2752 shows that this involution
commutes with splicing: the deep zero menus only use deep
queries off the message coordinates, and the resulting cell
swap preserves message membership because it fixes every
message coordinate. Involutivity gives equality of the ordinary
tables after their respective message splices. Evaluating off
the message coordinates proves ordinary hash agreement there,
also outside the domain since both extensions are zero there.

For ReceiptAgreement this gives the Direct and classified
word fields because their low byte is 0 or 4. Every genuine deep
query has low byte 231, so labels_eq with the common seed gives
the U field and also equality of ordinaryZeros at every place.
All ring queries have low byte 231, so the low and base-quarter
label functions agree at these equal zeros. This gives equality
of ordinaryVector. The whole focused hash agrees too: in its
canonical-quarter arm, read the same actual quarter at the
common zeros, and in its public/low arm use the corresponding
nonmessage word. The remaining arm returns zero on both sides.

The common raw ticket and classified replies give equality of
mixed. The top scan asks only tree kinds, hence its actual reads
are off-message; extra_scan_fixed gives equality of its optional
pair. The pair field of issuedSource is the defaulted optional
pair by scanInput. For the ordered tables use the focused hash
and vector equalities, as well as offerCarryOf_congr and
eligiblePaid_iff_of_schedule. The latter two apply because the
full classified and Direct agreements are stronger than their
scheduled and Direct premises. Equal carries give exactly the
same joint start. Equality of the higher propositions follows
by existential congruence over x, and the two observed calls
then agree. This produces every field of ReceiptAgreement for
the same pinned data as the paid draw coordinates.

## Issued evidence on the common catalog

Specialize issuedEvidence_of_sharedTests to seededPinnedData,
seededPaidTag and seededPaidAccepted. The site, background table
and trial-domain premises are those of the same installed draw.
PopulationScope.messages supplies the message coverage.
seededSharedTests supplies the prefix tests, and
seededSharedKeyBytes supplies equality of reached receipts at
a common issued key. Thus IssuedEvidence holds for the direct
rows of sharedData at these arguments. It is a statement about
that exact catalog and accepted set, so using it for a different
population still requires a comparison of the row constructions.

## Room for the shared catalog

For fixed d and f compare sharedData with orderedData d
(offerInputs input f), using the same domain, input, raw tickets
and sites. The only two replaced fields of DirectData are catalog
and accepted. Their uses in directSource are the two fields
signing.rows and signing.accepted. Neither is used to build the
mask or the fixed table of plan. At each member and hidden
half-pair, these two plan columns agree by reduction pointwise,
as in winnerMask and winnerFixedTable. The room_iff_of_columns
lemma then transfers Room between the two row families.

For the seeded application choose pinnedReads f, so the ordered
family is seededOrderedData. Its Room proof is the ordered
component of installedPinnedRoom at the same pinned row data.
Consequently the shared catalog and accepted set can be used
without any new capacity premise or a different placement law.

## Build AtDraw from shared issued evidence

The physical inactive-owner argument depends on the selected
member, its ordinary table, its raw ticket and the actual
offered state. The catalog and accepted mask of that member
are not premises. Generalize paidInactiveSuccessOfObservation
to its actual DirectData parameter. The old theorem follows by
using paidOrderedData as that parameter. For the shared draw,
run offered_to_eligiblePaid on sharedData itself, then use the
same joint owner start, observed carry and deterministic
normalized observation to obtain the required snapshot.

Ordering sharedData again with the same offerInputs is
idempotent. Its cache and quarter examination were already
built from its row fields and these offer inputs. The catalog
and accepted replacement did not change those fields. Thus
the existing offerAgreement, orderedInactive and orderedRanks
apply on the exact shared carrier.

Use directCache from offerAgreement. On this carrier,
cacheGrid takes the previously constructed shared IssuedEvidence
and the usual CacheLocal premise. orderedInactive and orderedRanks
supply the links. Now atReadout gives AtDraw exactly as in
winnerAtDrawOfLocal. The release comparison can be used to
supply CacheLocal by cacheLocal_iff_release. It is a premise
about the shared draw's readout, so this step does not require
equating its receipts to the old winner catalog.

## Use one fallback and readout on the shared population

Replace d in seededPopulation by sharedData on seededPinnedData
and pinnedReads f. Fill its orderedRoom with seededSharedRoom.
All other fields of ConcretePopulationSpec, including the
selector, active counting argument and matched member table,
retain their definitions. The resulting S.back and S.readout
are the jointly chosen fallback and readout for the shared
rows. Apply seededIssuedEvidence to S.back, with sites and
trials of the same PopulationScope. Apply sharedAtDrawOfRelease
using those rows and S.readout.

A release function already determined by the member raw ticket
and ordinary tape supplies the last locality premise. On two
usable copies with equal readout base, directRaw gives equal
raw tickets, and memberTape followed by readout.tapeAt gives
equal ordinary tapes. The factored function therefore has
equal outputs at every history and query. This is the direct
ChainReleaseLocal version of tapePolicyUpper, and applies
without choosing or replacing any release function. If a
consumer has not supplied the factorization, the shared
AtDraw theorem can take locality itself as a premise.

## The shared catalog is indexed by the grid's own tag

For a usable pair-grid copy i, the member returned by indexAt
has value the row in the first component of the plan's flatten
map. This is the member used by gridRow after stripping the
reserved prefix. By liftedPerm2752_row, movedRow of this member
is exactly the matched image in the definition of the grid's
tagRow. It is fresh by movedRow_fresh. Thus gridTag evaluates
to its proposal, which is some (seededPaidTag t) by
seededPaidTag_selected. Apply the equation on the shared
population itself, since neither its tagRow nor its lifted
permutation was changed by replacing the catalog. In
particular the shared catalog label agrees with the installed
grid tag and no usable copy has a missing tag.

## Opening inputs on the shared row family

For each shared member t, both S.d.row and S.rows retain
the pinned seed, full salt and game of seededOrderedData.
At the DirectData level the catalog replacement changes
only catalog and accepted. When directRows is evaluated,
pinnedRow and MenuSource.build rewrite only input fields.
scanInput rewrites the top pair and input predicates, and
directSource rewrites selector, rows and accepted inside
signing. These operations leave the seed, full salt and game
equal by reduction.

Consequently seeded_ordered_fields applies to either view.
After a proposal, seededGame_of_proposal gives the game
at that tag, and the start table equals obsHead of movedRow
projected to its first component. This is the ObservedRow
interface used by the opening comparison, on the same
shared member as the receipt comparison.
