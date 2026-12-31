# Read both owner captures at the actual degrees

Use [NonceOwnerBank2752](NonceOwnerBank2752.md) at ed82815fe and
AuditReaderTicket2752 at bbab84d69 on bramcohen/astra-w19-supplier,
including the latter's TreeEq argument. Under their hypotheses the
additional conclusions for Receipt.Fields are

    l.r.reads.left = r.r.reads.left
    l.r.reads.right = r.r.reads.right
    l.r.reads.ring = r.r.reads.ring

and equality of the owner segment of siblings. The calculation uses
History on each **physical** run. It needs no equality of capture
degrees with a model or with the selector reading.

## Physical witnesses

For one receipt write v,i for its actual pre-offer and return states.
Take exactly the snapshot R from the support lift of NonceOwnerBank.
Write a = R.before and s = R.after. Keep the witnesses used by
snapshotOfReturned, in particular History, the OwnerView at s,
Done from s to i by Reached.exactReturn, and OrdinaryRows x a
from origins.history. The front and launch from ordinary.logged
are for this very x. The diagonal pairedHit of the receipt gives
TreeEq D s i as in AuditReaderTicket, where D = top (owner K)
and K = profile p. Its argument for the actual ChosenOffer gives
TreeEq D v i. Thus TreeEq D v s. Furthermore

    ∀ z : Slot R.height, Unchanged v s z.

Indeed on both callbacks use Cache.Keep.offer with the singleton
containing z and compose the body equations through i. This needs
no liveness at v. In particular it gives all offsets below 64.
For getWord32 at +48 use quarter_word32 at false, simplifying
as in SignLogA5CacheReads. For the two quarter links use the
same lemma with the indicated Boolean, as in PeerView.links.

By Retained.menuDegrees on the logged front, degree a j equals
Forward.value l.r.a j for j < 2. The bound ≤ 7 follows from the
first front's ready.parameters.digits. For the two selector bytes
use the proof of Retained.menuTurns on the receipt's own front,
launch and held.left. Its only use of KeptCopy is copy.inputs at
the slots 0x1440 and 0x1448. This gives the direction values at
0x1444 and 0x144c in v. The tip changes only x17. Shared.accepted
therefore equates both degrees between the physical snapshots and
both Row.side booleans between the tips. Restore profile K by
Retained.idx. Shared.word and Shared.place equate the two rowIndex
values, say r₀. Take o : Owner p of value r₀ by PathWire.owner_bound,
routeFacts, routeHeight_eq and snapshotSize.

## Reads at a common rank

Fix a sector t and take the same rank m on the two sides by
Snapshot.selectedRank on the first, equality of picks by SameControl.2
through B, then pickMatches on the second. We need both present
and matchesPointer on each side. All coordinates at this rank
agree between the two physical vectors by the support lift through
L. The physical zero tuples agree by eligibility. Therefore if
each side supplies any fill satisfying AtRank for these data,
the nodes agree at every e ≤ 7 by the common root lemma in
ReaderPhysicalCold2752 at a8a7db619. Explicitly take d = 7−e in
atRankValue, project the equal labels by wireLabel, then use
smallWalk and limbsUnique on the two small triples. This applies
also to fills built from specific pointers, independently of the
existential choice inside readFill.

* For t < 2 let P be R.pointer o side, side.val = t.val. Unfold
  matchesPointer to get linked at P itself. The first conjunct
  gives a live half slot at P. Apply History.halfStored there.
  It gives load s (P+24) equal to the node of halfFill at P
  at degree a 0. To see that this fill satisfies AtRank, repeat
  Snapshot.readRank with the supplied linked witness at P in
  place of mem.choose_spec. In detail take each child at sector
  Width.child and rank Width.coord from linked. Its quarterAtRank
  satisfies QuarterAt by realOperands and quarterRank. Substitute
  the two pointer equations and apply readQuarter at the two
  live slots. This gives the two input equations for halfRank.
  Hence the two loads at P+24 agree at the common degree 0
  table entry, even if different slots could realize that rank.
* For t = 2+2*u+b with u,b each zero or one, matchesPointer gives
  the live quarter slot and the equation from the b child of
  R.pointer o u to its address Q. Reduce the quotient and
  remainder of t−2 and the Boolean test by cases on u,b.
  History.quarterStored at that slot gives load s (Q+24)
  equal to the quarterAtRank node at degree a 1, and
  (s.getWord32 (Q+48)).toNat equal to the value of (cell o h m).2.
  The latter is independent of the snapshot. For AtRank use
  realOperands and quarterRank directly. Thus the two capture
  loads agree, and the two nonce values agree. In particular the
  nonce writer is the retained quarter birth in quarterRead,
  including the case of a hit after an earlier fill.

## Identify the actual addresses

For either side, follow r₀ in TreeEq D v s through the chosen
pointer at level zero. This uses the one-bit root path and D
extensions as in TicketPaths. At the resulting address the
children pair agrees. Its first and second components are the
two Row.half.child reads of the actual tip. To verify this,
use Entry at the terminal pointer from the TreeEq proof. Its
8-byte alignment and the upper bound give aligned base P₀+16
for the two 32-bit loads at P₀+16 and P₀+20, without wrap.
Expand getWord32 to extractWord32 of that word at indices 0,1,
as in At.pair. These are exactly Lower.children. Thus each actual
half child equals R.pointer o at the matching side. At this live
half slot use Unchanged above at offset 48 to identify both
quarter links with those of s.

Write u,b for the two common side bits. Use the half result at
1−u for the left record. Use the quarter result at 2+2*u+(1−b)
for the right record and at 2+2*u+b for the ring nonce. Transfer
the loads from s back to v by Unchanged.mark and the nonce by
the offset 48 equation. The memory of tip is that of v. The three
projections of load at address plus 24 are exactly the fields
of Opening.record by associativity of word addition. Apply bytes
and toNat, then unfold Retained.reads and collect.

## Owner siblings

Use TreeEq D v v' between the actual pre-offer states from
AuditReaderTicket and compose with TreeEq D v i and its counterpart
on the other side. For q ≤ D follow the common row bits down to
the sibling at level D−q, taking the opposite last bit. This path
has length q+1. The two pointers computed in the pre-offer states
agree with those at their own returns. The words at offsets 0,8
at the returns agree by TreeEq. This is exactly the ownerNode
equality of Earlier.Source in SignOwnerWalk, whose memory state
is the return and whose observed pairs are taken before the offer.
Apply Retained.source on this disjunct with index
slot (ownerStart K + q) on each side. Applying HT3.value proves
raw sibling equality for the entire owner segment.
