# R.12 — matching the owner exit in the winner test

Paper following #678. Module references, addresses and bounds are
measured from f490388a8905af3ce8f8badea8637b0502dc5871. All logical
conditions are exact. This describes a joint choice of the two
synthetic starts. It does not assert that the existing two choices
are equal. Module names beginning Nonce omit Uniform2752.

## One witness for both synthetic starts

For input, place p and c : Fin (newCT 0), choose one b satisfying

    Isolated.PostSeek input p c b  ∧  A5.LocalSeek p c.val b.

Here are construction details using ReaderJointReset2752 and
NonceMixedSeek. The stronger witness matters because equal carries
alone do not identify independent Classical.choose terms.

* As in ReaderOwnerBoot2752.fixedBoot run Signer.Counts.run on
  the initial state with PC set to 4332. Before taking the base,
  also run Signer.Narrow.run at the output PC. For its result v,
  allCounts.from_rows counts row (fun _ _ => rfl) gives HasCounts.
  The table for FixedBoot follows by HalfDecode.from_counts on
  (row.tables counts.ht3 counts.ht0).2. For its high memory field
  compose Narrow.Done.frame (addresses at least 0x40000 are at
  least 163440) with the frame of counts. Use this v and boot
  in the construction of Starts instead of choosing just FixedBoot.
* Use dummyPick, FixedBoot.primed and FixedBoot.clear as in
  ReaderOwnerStart2752. At the resulting pre-seek state
  S = (ownerStart v 0 a p c.val).setPC 0x69cc retain HasCounts
  by allCounts.preserve. Use the frame proof of normTable in
  SignLogCapChildNormInputs2752 with CountCell.bounds. The
  interval is [0x10000,0x40000), so the three install writes,
  the exceptional writes of attached_frame' and the six pay
  writes are all outside it. The same bounds allow preservation
  from S to b by seek.storage as in NonceIsolatedStart.
* In ReaderOwnerSeek2752.seekInstalled retain two additional
  conclusions from the very dispatchInstalled producing t,run,out.
  Counters.dispatchFacts start.pc start.stack start.depth run
  gives the count 1150000 and JoinHeaders.Installed.
  Counters.dispatchPad out gives the zero pad at 0x18f8.
  Together these give FreshCounters and headers exactly as in
  SignLogA5Search2752.seekHeaders. Keep the existing InstalledCut
  and KeptCopy. This step needs the full dispatch run, not just
  the shorter tree run projected by InstalledCut.
* Carry these fields through Synthetic.seek. Also retain the
  zero label words from kept.labels and wipeZero on
  [0x44000,0x48000), as in ReaderOwnerClear2752.wipedTriple.
  Use the lane proof of NonceMixedSeek.localStart to get the
  LocalSeek.zeros field for i < 8 · (height p).count. It uses
  (height p).count ≤ 64 and offsets 0, 8 and 16 from 32 i.
* Finish PostSeek as in jointIsolatedStart, including the existing
  carry and pos. For LocalSeek.start use S and seek. For OfferAt.pos
  use the same position proof. For OfferAt.tag use seek.ready.fields
  at 4328, the preservation across install of that field and
  coords.first from Stores.decoded' with pay_args and paid_decode
  as in normFields. Convert the word with p.1.isLt as in
  SignLogA5Offers2752. This supplies all LocalSeek fields.

Use the joint choice for focusedEntry, retaining focusedEntry_spec
by projection. In the ordered construction take the common start
at k : Fin (2^64) to be this focusedEntry at ⟨k.val,h⟩ when
h : k.val < newCT 0, and the old ownerStartAt otherwise.
This gives LocalSeek and High on both branches. On the first
branch use the high field of PostSeek.

For integration one can keep the old ownerStartAt_spec intact,
giving the new function a separate name. Use it consistently in
OwnerInputs.withCarry, NoncePointOffers and the two congruence
proofs in NonceOfferAgreement and NonceWinnerOverlay. Use the
two-field specification in reachedStart_iff and NoncePaidInactive.
At this revision the uses of ownerStartAt_spec there discard
the old third conclusion about address 5120. No such conclusion
is claimed for the joint choice. The selection depends only on
input, place and carry and thus preserves congruence in the carry.
Rebuild paidBase and its users with the same focusedEntry. In
particular do not change just the start in the replay proof.

## The two focused hashes agree where Checked reads

Write H for a table, h = extend D ∅ H, S for the pinned seed and
Y = phiShift D book S H for the shifted table of #678. Assume
Bank.book ⊆ D. For the fixed place define

    Z = ordinaryZeros S h p
    g = Count.Ordered.focused p Z h
    G = Owner.extend p (focus E p (fun j => Y (leaf.block p j))).

Here g refers to the focused function in NonceFocusedInput and G
is exactly the hash in the ownerExitOne field of paidBase.
For any snapshot e and any labels L of the right type,

    allowed L e q → g q = G q.

First, at a query with row2752 q = some (.leaf p) and E p q,
G returns the extension of Y at q. If q is in D the leaf index
is the subtype pair of its D index and this very row equality,
by layoutWith in Uniform2752MaskOwnerWitness. Apply Owner.on_row
and the positive focus branch. Outside D no index can project to
q and both extensions are zero.

Split allowed in NonceDependencies. At publicAt p q the row
equation is a field. The Direct byte 0 or 4 excludes ring queries
(byte 231), hence E holds and phiShift_off_quarter applies in D.
Use focusedSame. For a dependency unfold its two branches at
t.val < 2 and the option k. In the earlier branch joinPacket has
row zero and stepPort has degree 6 − j.val below 7. In the later
branch stepPort has the same degree bound. Each of these three
cases is lowAt, has the leaf equation by ringRowAt and cannot
be a quarter by Physical.ring_inj and the row or degree test.
Again apply focusedSame, E and phiShift_off_quarter.

The remaining branch is exactly ringQuery (packets p (canonical p) i).
Here canonical p = zeroMenu p. The second disjunct of E holds
and ringRowAt gives the row equation. Use focusedQuarter and
phiShift_at_zero. To identify deepZeros D S H p with Z use
labels_eq on the masked and unmasked extensions. The deep packets
are in D by Bank.included and mask_deep_query leaves them unchanged.
Unfold the two locator formulas. Thus both sides return the value
of H at the same actual quarter packet. No equality at arbitrary
queries on the rest of the leaf block is needed.

## Positive owner exit

Suppose p is active in the ordered cache of #677 with the joint
starts above. Let c be the second component of (Uo₀ hb C).t p Y
for C = paidBase hb input. The one remaining carry premise is

    (offerCarry t p).val = c.val.

By the subtype bound on c the ordered start is now literally
focusedEntry input p c. From activity get orderedTable p = some e.
Unfold Ordered.observed and use checkedSome. This supplies i,
At zeroExit g b i and allowed on every read through i, rewriting
the observed result to e. The preceding hash comparison supplies
the keep premise of at_iff exactly as in checkedReplay. Thus
At zeroExit G b i. The zeroExit definitions agree by reduction,
so i witnesses Owner.first Owner.zeroExit G b. This proves
¬ (Uo₀ hb C).W p Y by its definition and the reflexive place test.
In particular the proof uses the positive first predicate. It
does not equate that predicate with the existence of a zero exit.

For a Reached winner, activity follows by wins_active. Its paid
receipt l supplies EligiblePaid by Receipt.At.eligiblePaid. By
offerCarry_eq, the carry premise reduces to identifying the
actual (Payment.result l.x .ht0).2.2 with the carry extracted by
rec0 on Y at p.2 and p.1. This comparison and the three upper
zero exclusions are still gaps. The joint choice is a proposed
source change requiring Lean integration. No conclusion about
a failed earlier pick follows by reversing the positive proof.
