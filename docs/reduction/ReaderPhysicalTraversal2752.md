# Owner traversal with two answer functions

Use the A5 sources at d6e732d35. Write q = x.h and g for the
second answer function. In the following definition the argument
order after the predicate is q,g,p,s,t,L,R.

    def AcrossBudget (P : MachineState → MachineState → Prop)
        (q g : Hash) (p : Place) (s t : MachineState) (L R : ℕ) : Prop :=
      ∃ u w i j, Prefix image q ownerStop s u i ∧
        good g ownerStop (.leaf p) t w j ∧
        ((P u w ∧ Typed w ∧ i+84845 ≤ L ∧ j+84845 ≤ R) ∨
         ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
           u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧
           Kept s u ∧ i+(k-45) ≤ L ∧ j+(l-45) ≤ R)

Use the following hypotheses, in addition to the parameters
of SignLogA5Induction.progress.

* Cross from the physical and model first seeks a,b, launch, init,
  height equality, Held and the initial Seeking of ReaderPhysicalMixed.
* The fixed left shot, its returned path from the cut u₀ and
  the left prefix to a of ReaderPhysicalPreview. Use that same
  front for the ordinary rows and the high table. Take the
  normalized deep labels and the common zeros of ReaderPhysicalCold.
  Require equality of the two projected vectors on the reference
  snapshot's present ranks at every degree, and equality of q
  and g at PublicAt x.p as in ReaderPhysicalPublic.

The target is

    AcrossBudget (SuccessAt x a b) q g x.p a b
      666311421 (CYCLE_LIMIT - 33688580).

Only this suffix uses g on the right. The earlier right payment
in Cross is allowed to use a third hash. In this proof a slot
count means OwnerPass.slots, distinct from the size of the cache.

## Induction and path data

Write ReachLeft s for ∃ i, Prefix image q ownerStop u₀ s i.
Use strong induction on B, generalizing s,t. Take ReachLeft s,
Held a b s t and Boundary x h s t B. Prove AcrossBudget with the
same P,q,g,p and starts s,t at allowances

    B + 40*slots s + credit s,    B + 40*slots s + credit t

where credit is OwnerPass.credit. Use precisely the two constructors
of Boundary, with B = rank at seek and B = rank + suffix n 0
at a fresh row. Preserve Both including left Origins and both
Control proofs, the shared layout and counters and one finite
set L of live cache slots. The scan and match continuations keep
this same induction hypothesis at the original B.

For a walk of bound m keep OwnerWalk.left, right and physicalRun,
and use good g for modelRun. For Steps with no queries instantiate
OwnerExit.stopped separately at q and g, then drySteps with the
empty lists. One may also keep the original OwnerWalk q on such
a segment and add the right dry walk at g on the very same states.
This is useful for RootScan and Reach, whose existing fields then
typecheck unchanged. It follows at the constructor using the same
Steps proof, not from arbitrary OwnerWalk q. For a walk containing
a query use the mixed rules below. StableWords.quiet on each side
preserves its credit, and on the left preserves slots. Thus
prepend the left Prefix by trans and the right good by goodTrans
at g. On retry compose the left lower, count and kept frames.
This spends at most m on each side. Weakening changes no endpoints.

Thread ReachLeft explicitly to every continuation that may reenter
the induction. A walk advances it by its physicalRun. In indexed
pass the updated witness to next after childPair, headWrite and
save. In the bucket loop pass it as an additional argument at
each list suffix. In the again branch of the offer rule pass
the witness advanced by left.goodTotal's prefix **before** invoking
again, then advance it by reload. In the empty branch pass it
after scan and the empty move through the empty continuation all
the way to RootExit.seek. This suffices even if Reach forgets
the paths. Each use of the induction hypothesis below is at a
strictly smaller boundary value, as verified below.

## Seek, descent and supply

Use endAt and limitAt from the paired frame finish and descriptor
limits. If j ≠ 1 and the left node is full so is the right.
The two fullMiss calculations take five steps to the miss site,
using frame_ne and the common height. Apply MissSite.dry twice
for three more steps. Each cut costs 49, so the total needed on
either side is 5+3+(49−45) = 12, below the rank floor 84845.
The stack and frames come from the left miss proof. Otherwise
Both.openAt gives both open tests, including the root exception.

At j < h.count split the common Resting witness at j. For idle,
the cursor is zero on each side and the common row step n
determines source j n. Use First.descendRun on each active
frame. Push the waiting pair, move Both by the two kept frames,
and seek at that source with the returned PCs and pointers.
For paused, restore both rows with their common n,k and Drawn.
In particular the address at offset 28 on either frame is the
partner at k. Proceed to scan below. The paused constructor gives
1 < j, so it does not occur at the root.

At a leaf with room retain the original Seeking witness. Apply
the one-hash preview there, before the mixed test, using ReachLeft.
Its strengthening uses only the unmodified A5 induction with q
on both sides and has no recursive call to this theorem. Thus
the two table bytes, child ranks and all requested degrees are
covered even when this invocation will later be discarded.
Execute tipTest for six steps on each side. Move Held and Both
and take AtTip parameters from the respective front as in
Seeking.tip. The test is ordinary and the same left test endpoints
may be chosen for the preview. The args and both high table
bytes agree. Apply ReaderPhysicalCold and ReaderPhysicalPublic
to Book.tipRun with the advanced left history. Finish each side
with its own Result. The left Birth proves origins.tip. The two
Result fields, the plan and flag equations and the walk frames
give the descriptor and directory tip updates. The common row
count increases only at j. Head room, active, spacing and control
are preserved by the two finish updates. Count stays nonzero by
quiet.number. Pop the waiting pair on the spine. Its source
equation and the two finish pointers give the parent at j/2 and
its resume PC. Apply supplied and returnTo on the popped frame
and the other resting frames. This is the fresh constructor with
the enlarged cache set.

## Scans and deep matches

In a fresh row use k = 0, the supplied child address and link to
the parent. In a paused row use the restored k. For every
k+i < count n, Book.tag on the source at n/2 and the peer at
k+i identifies the two tests of Lazy.equal. Their bounds are
Drawn.fromCount and otherCount. Choose the left Deep.Plan. In
the none case transport each earlier failure by the reverse
implication of Book.agree. In the some r case transport the r
failures and the success at k+r. This also proves the same first
index when several records share a tag. Use fresh or suspended
on this plan and its image. Their ordinary steps yield the two
Outcome witnesses. Move Both and the spine by scanUpdate at j,
with no count increment. For none the cursor is zero, rest.exhausted
restores the seek boundary at j and the two PCs and pointers
are those of Advanced. For some r, the new saved partner is
at k+r+1 on both sides by Hit.saved and rowLink. Keep the two
MatchedRow records and room as in Scanning.run. There is no
return to the induction hypothesis at an intermediate match.

For j ≥ 4 use the mixed matchPair of ReaderPhysicalPublic.
Stored low and high words and the plan identify the new row,
the left WriteAt extends origins.deep, and the two Returned
updates give the common bumped count, copying menu inputs and
preserving head room. Use directory.deep for the other tables.
The saved partner at j still corresponds to k+r+1. Pop the
waiting frame. Its source equation identifies both pointers
with the parent expected by the fresh row rule, and deepRest
preserves the saved child cursor. Use the two returned PCs,
last.supplied and returnTo to enter the parent with its row
index m. This is MatchCut.deepReturn with the two distinct hashes.

## Indexed insertion and root buckets

Otherwise j = 2 or 3. Use the mixed childPair, retaining the
Pending and Staged fields with the common answer. The key is
childTag of that answer. Apply Directory.pending and use the
same items and ends at this key. The low and high words from
Staged and the link, address and labels of at_candidates give
the Candidates hypothesis of both_appends. Its bounds use
live.index at every member of this bucket. Thus headWrite
compares one Accept test at bound 256. On failure the tables
are unchanged and both PCs go to miss. On success the old
terminal link is written with the common record address, the
list becomes items key ++ [new address], its end becomes that
address plus 28, and the other lists and ends stay fixed by
apartness. Apply Staged.accepted, obtaining Terminal and Linked
for origins.indexed, the three-step commit, both IndexedRow
updates, and the paired directory, control and twin facts.
Only now count the insertion, once at j. This construction
covers empty and nonempty previous lists.

Pop the waiting parent as above. Here j/2 = 1, the saved partner
is preserved by IndexedRow and the root cursor starts at zero.
The source count before insertion was n/2 by the supplied
Drawn equation after bump. Thus IndexedRow.root gives the same
supplier tag. Use rootPair with the shared directory and source,
then cut.start for the two chains at the same list and key.
Root entry is ordinary and uses 15 steps. Move origins by the
off-cursor frame. Induct on the remaining list as in Reload.loop.

* Use both_scans from the paired chains. Keep RootScan q and
  its right dry execution at g as described above. When the
  list is empty the PC is seek+204. The four-step empty move
  gives Moved on both sides. Transport the book, descriptors,
  directory and origins along the same Reach by their empty
  continuations in bucketExit. RootCarry.exit and rootEnd
  supply RootExit and Update at 1 with increment zero. Compose
  with root entry by rootTrans. This returns to the outer
  induction at root seek.
* For head p' and tail xs the PC is seek+176 and scan_suffix
  puts both selected addresses at p'+28 with chains for xs.
  Apply scan.offer with the common paid field, side bit, source
  and twins. This ordinary five-step segment yields the two
  stations and Roots. Use the mixed offer calculation of
  ReaderPhysicalPublic. On selection keep Origins.onHit using
  the same Reach, roots, pairedBook and rewritten right Done.
  This is exactly SuccessAt with the extra right Typed as in
  ReaderPhysicalPeer. Retry returns immediately. On resume
  use the two Done and Resume proofs with st.next. Its ordinary
  reload restores the callers in 19 steps and advances Reach
  by one constructor. The suffix chains are those of xs and
  count remains nonzero by resumedPositive. Invoke only the
  list induction here. The visited head is never retested.

## Explicit accounting

Use the functions of SignLogA5ReserveRank, ReserveScan and
ReserveMatch. R denotes the current rank, F the next rank
without a fresh suffix and z the old count at the written node.
Ranks include 84845. The fund debit is 3400 for j < 4 and
706+12*z otherwise by differencing the charges at z+1 and z.
Inventory and room put that extra record within capacity so
truncated subtraction does not lose the debit.

1. At idle descent funds and saved stay fixed. The source
   doubles the index or doubles it and adds one. In each band
   below 64 the descent reserve falls by 18, covering tests+12.
   The cost is positive. At a tip saved is unchanged and the
   parent descent can add at most 108. Supply costs at most
   54+4*z by Waiting.fromCount, and the test plus mixed tip
   including the cache-credit difference costs at most 270+7*z.
   Their sum with 108 is 432+11*z ≤ 706+12*z. Hence the new
   fresh rank plus the actual test and tip cost fits and the
   new boundary is strictly smaller.
2. At a scan use B + owed = R + suffix n k, where suffix is
   50+4*(count n−k). Fresh has zero owed and paused has
   exactly this suffix by cursorNat. An update of the cursor
   changes saved and owed by the same amount. Fresh overhead
   is 19 and paused overhead tests+22 ≤ 28. On exhaustion the
   new owed is zero. The scan costs at most 33+4*(count n−k),
   leaving at least 17. On a hit the new owed is the suffix
   at k+r+1, a decrease from the input suffix of 4*(r+1).
   The scan costs at most 37+4*r. Thus F−40 plus that cost
   is ≤ B, with F−40 < B. Use this reduced allowance at the
   match, where F is at least 84845.
3. Restart notation with R at the match. sameOwed on the saved
   partner and the new layout preserves saved. Thus F plus the
   fund debit is ≤ R+108. For a deep match the extra suffix
   and walk cost at most 54+4*z + 7*z+55. Adding 108 and 40
   gives 257+11*z ≤ 706+12*z. Hence F plus that suffix and
   walk fits R−40. For an indexed match the debit 3400 covers
   108+40+2613+33. Here 2613 = 42+2568+3. On rejection
   the remaining three plus the unused allowance of at least
   four pay the seven for heapMiss. On acceptance the new
   root rank plus 33 fits R−40−2613. In both cases the next
   outer boundary, if reached, is strictly below the original B.
4. The indexed 33 splits into 15 for root entry and 18 for the
   loop. With N current slots and root rank F the loop has
   F+18+40*N before the separate offer credits. Empty costs
   14+4. A nonempty bucket has N > 0. Scan and dispatch cost
   14+5, leaving F+39+40*(N−1), at least 84845. The offer
   spends its own credit on resume by ReaderPhysicalPublic.
   Reload and the next loop need 19+18+40*(N−1) in addition
   to F, leaving two spare. The empty exit has the unchanged
   root rank by rankSame and the current slot count. This
   accounts for every rejected offer, even after multiple
   reloads. The two paths use their own actual lengths throughout.

Finally apply this induction at the initial seek. Reserve.initialRank
bounds the initial rank plus 40*1150000 by 430570489. The
OwnerPass credit is at most 158869778 on each side by the fresh
amounts. The sum 589440267 is below 666311421, which is at most
CYCLE_LIMIT−33688580 by initialBudget. Weakening gives the stated
target. The left cut and typed endpoint argument of Preview
excludes retry. ReaderPhysicalPeer supplies the right Returns.
For a matching right payment with g its own answer function,
ReaderPhysicalFitted supplies the further ModelRun and success
conclusion. The comparison with a common installed suffix uses
only the typed return and Returns.
