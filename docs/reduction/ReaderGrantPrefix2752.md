# R.12 — successful grants and an exact word test

Paper for f490388a8905af3ce8f8badea8637b0502dc5871. All tests below
are logical equivalences or sufficient conditions. No empirical figures.
Use the represented paid copies of ReaderVisibleSeed2752 (#667),
with ordinary hash h, posterior digest H and common selector fib at
each tag. This note does not assume equal digest tables.

## Which words can a visible class need?

Fix a tag, annotated history E and nonpadding unframed q. Consider all
Fresh witnesses in WordAt for this key. If there are none, use none.
Otherwise let w be their common h(q), by recovery off msgCoordinates.
For each witness let d be its own tapeAt and call it fixed if rule
returns some, free if rule returns none. These names refer only to
this option, before getD. They do not classify charged events.

**Every fixed witness returns w.** Expand ordinaryWord and rule.

* At deepAt = some c the cell is not out. Returning some requires
  nonseed and genuine operands. Thus D at this location is reply on
  the actual packet, which equals h(q) by the cell encoding and
  deepAt_some. A missing operand can only turn this reply into none.
* The Form branch and the no-gate branch return h(q).
* At gateAt = some s use gateAt_some and the selected family's
  dec_enc. Quarter, recorded and upper each return their W at
  the encoded query whenever they return some. For middle, find?
  returns a candidate with Match. Apply candWord to that member of
  the painted list. No comparison of classical choices is needed.

Consequently the exact test for Compatible is

    (every fixed witness has d = w) OR (every free witness has d = w).

Indeed the first clause permits none and the second permits some w.
Conversely any implementing none forces the first clause. For an
implementing some y, a fixed witness forces y = w, giving the second
clause. Without a fixed witness the first clause is vacuous. This
also follows from compatible_iff. Thus even different rule options
are harmless unless **both** kinds have a witness whose fallback
differs from w. The witnesses can be different copies and tapes.

## A sufficient condition on reached signs

For each ordinary Signs witness with payload some z let u be
Signer.IssueWire.wire.salt z. Require that u occur among the salts
visited in the **posterior** ewalk for this message up to and
including the first success, or in the entire walk if it fails.
Use the posterior game's own line, start and fuel. This is a gap.

With l the posterior lookup, define

    atSalt(l,u) = some a   if l = some (u,a)
                  none     otherwise.

Then H(u,m) = atSalt(l,u). To see this, induct through
Alias29ColumnTabs.ewalk starting at the empty cache. Every cached
entry in this walk records a prior none at that coordinate. A cache
hit therefore skips only a none, and a new none preserves this
invariant by update. A some ends the walk immediately and opening
maps that exact value to the salt-answer pair. This proves the claim
also for repeated salts and for exhausted fuel. No comparison of the
two games' line functions is implicit here.

Now FrameCoordinate gives

    h(msg u m) = fib((u,m), atSalt(l,u)).

In particular the right side is determined by the tag and the
single successful entry issue m l (some z). It works even if the
installed opening differs from l. No ticket is added by a failed
issue, regardless of its annotation.

## Transport through a reached history

For any history in a Fresh witness, each issue in that history
comes from a previous Signs witness of the same copy with exactly
the recorded payload. Induct on the path index. The initial history
is empty. A stopped step preserves it, an ask adds no issue, and
a sign adds its payload with the prior history as tail. The prior
index is below the path bound. With Empty the view is emptyView
by extensionality. This uses only the ordinary path, with no
assumption about simulation by the target desk.

Equal entries erase to equal histories by forgetting the lookup
field of each issue. More importantly, they have the same successful
annotated entries. In Installed.tickets rewrite SplitSalt.ask as msg
and use the preceding formula at each such entry. For each place p
the set is the image restricted to p of these entries under

    (m,l,z) ↦ Draw2754P.read point2752
                (fib((u,m), atSalt(l,u))).toFin.

This proves both inclusions, including repeated issues. Rewrite
the set equality before comparing the dependent subtype in Grant.
With equal profile and cap this gives equality of available at every
location and equivalence of grantHide at every slot for this history
(use point2752 in both). The same transport works under the weaker
premise that the displayed place-ticket pair is common for matching
successful annotations, even if the words themselves differ.

## Sufficient menu comparison

Here is a checklist for proving that the fixed/free decision is
common, hence passing the exact word test without inspecting d.
Use the preceding transport for availability and for hidden when
instantiated by grantHide. In addition require the following
equalities on the two menus at this history.

* The seed is common. Apply Installed.labels_eq to the unmasked
  hashes using recovery on deep packets, as in #667. Thus gen and
  the operands agree. kind and deepAt use the same siteOK and
  packet encoding. miss agrees by availability.
* For quarter require common pnonce. The locator, zero labels and
  both availability tests then agree.
* For middle require common kind and equal candidate source lists
  after mapping Prod.fst, with equal srcVal and hidden on their
  occurrences. Match sees only source values and ops. Skipped sees
  only variable membership and hidden. Thus existence of a passing
  entry, exactly the isSome test for find?, agrees. Painting changes
  no source. Even order is unnecessary if one proves equality of
  the sets of source lists instead.
* Require common recorded predicate and keep, and agreement of the
  upper chain's physical test and upperRelease on chain queries,
  and fixedP off chain. Neither liveOp nor liveLab occurs in UData.ans.

For precision about gateAt, common quarter and middle decoders
follow from isQuarter and kind. These fix recordedCell, and keep
fixes actualUpper. Rewrite the two cell finsets by extensionality
before comparing the dependent cell types. At each family index the
predicate that some cell decodes is now identical. By function and
proposition extensionality the first classical choice of index is
the same. At that index the decoded cell is unique by Option.some
injectivity. Apply the corresponding test above. No equality of
whole Family structures or of hashes on message queries is used.

## Specialization to the pinned ordered menu

Take pinData with the decoded seed of #667, common base menu b₀,
offerInputs at the common signing input, winnerOrdered, and
withPolicy at a single raw-table release policy. Here b₀ is a menu,
unrelated to a fallback tag. It suffices that the input to
winnerOrdered has the pinned seed, recorded, examined, keep and
fixed fields and the indicated release. Thus posteriorData can
update signing fields without affecting this argument. For this
specialization the menu comparisons above follow from equal tags,
equal annotated histories and equality of the successful ticket
sets at every place. In particular no agreement of readOne or
readPair is required for this word test.

**Ordinary inputs.** Write raw for the common raw table and h,g
for the ordinary hashes. Use the lifted member identities of #671.
The seed is common since pinData reads the moved decoder label and
the proposal records that very seed. By #667 the hashes agree off
the message image. The following are measured address tags from
DirectGate.Direct, Physical.class_cell and ring_low. Direct cells
have low byte 0 or 4. When cls q = some i, use parsedK then
class_cell for the same alternatives. Tree cells also have these
alternatives. Ring queries have byte 231. All these addresses are
therefore outside the image.

**Offers and zeros.** We have Scheduled raw h g since on every
query of the indicated list having cls q = some i we have g q = h q.
Also g q = h q at every Direct q. Apply eligiblePaid_iff_of_schedule
to every paid witness and offerCarryOf_congr at every place.
Unfolding offerCarry gives offerCarryOf on the raw table and hash.
Hence the higher propositions in offerInputs agree by propext and
the starts agree by OwnerInputs.withCarry. This uses the carry
congruence lemma, with no attempt to identify two arbitrary paid
witnesses. The common unmasked U from labels_eq gives equal
ordinaryZeros at each place by the locator formula.

**Table and vector.** In focused the existential selecting a
canonical packet is independent of the hash. On success the two
reads use the same packet at the common zeros. Otherwise publicAt
implies Direct, lowAt implies a ring query and the unused branch is
constant. Thus the entire focused functions agree. Both inputs to
labels in Count.vectorAt agree by ring agreement and common zeros.
Substitute these equalities and the offer equalities in
Ordered.observed, including the allowed argument of checked.
This proves equality of orderedTable and ordinaryVector. Neither
winnerData's accepted field nor withReachedCatalogBy's catalog
enters these expressions.

**Cache and painting.** Rewrite the table and vector equalities
before comparing dependent indices. In Ordered.cache all remaining
fields except readOne and readPair now agree by definition, so
one cache is the other's reread. In particular success, active,
valid, value and selected agree. The quarterExam predicate agrees
by orderedData, including its packet equality. extraRecorded uses
only active from the cache. Apply candidate_sources in
ReaderColumnMaskOnly2752 to the examined data. The kind is fixed
by active, srcVal by value and the fixed sources. Mapping paint
preserves the source lists. In fact the painted lists themselves
agree since paint tests only the sources and uses the common ring
word or zero. At the common erased history rewrite the ticket sets
in grantHide and available. Cache.hidden is false at none and the
conjunction of valid and hide at some, so it also agrees.

**Scan and upper cells.** The mixed hashes agree pointwise because
mix uses the hash only on classified chain packets and otherwise
uses rawRef. For every keptScan query use TopReplay.treeList and
Top.scan_queries as in clean_normalized to get tree agreement.
Apply extra_scan_fixed to obtain common normalized and keptScan.
The signing pair in scanInput is therefore common even on failure.
Apply rootCells_packet_congr at this pair using the merge and both
repeat classifications as in clean_packet. This gives the same
rootCells added by compiled. For the chainPacket field of
MenuSource.build use AllRow.undoPacket on each side and the
packet equality of scheduledPackets, or substitute the equality
of mixed hashes. upperRelease is the same policy at the same raw
table and erased history.

Finally pinnedRow adds the same Direct and extraRecorded predicates
and the same quarterExam. scanInput and compiled add the common
scan and root cells to keep and fixed. Cache.install takes its
profile and cap from the common DirectData. SignedRow.menu sets
point2752 and Signing.menu changes only payload. This supplies
every comparison above. It does not prove that the raw policy
satisfies the separate upper release obligations, or that a
particular construction with a different release has this property.

## Remaining obligations

Finally CatalogOn and PairTest give SignTest by signTest_of_pair,
independently of the grant argument. Together with the word test,
the coordinates of #667 and nonemptiness this gives PaidPaths by
paidPaths_of_coordinates. The reached PairTest, the prefix or
weaker ticket premise, the represented population and its pinned
policy instantiation are still gaps for the concrete construction.
This argument supplies no mark, fee or machine comparison.
