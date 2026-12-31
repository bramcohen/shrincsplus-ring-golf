# Lower carry transport for two eligible payments

Use the namespaces in [NonceBuilder2752](NonceBuilder2752.md), Payment,
and ReaderPhysicalEligible2752 at 3756a6acb. This extends the fixed-key
argument in ReaderUpperAcross2752 at ddf80cc48. The right builder and
its physical setup must use y.h throughout. The hash switch is confined
to the search suffix after setup. Its requests all belong to PublicAt.

## Statements

~~~lean
theorem eligibleResult {x y : Paid} {d w e f u v s t : MachineState}
    {l : Layer} {r : RawTable} {S : Loc → BitVec 256} {H : Hash} {p : Place}
    (lx : Launch x d w) (ly : Launch y e f)
    (a : Entry x d w l (input x l) u s) (b : Entry y e f l (input y l) v t)
    (ex : Eligible r S H p x) (ey : Eligible r S H p y)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0)
    (inc : input x l = input y l) (hit : (result x l).2.1 = true) :
    (result x l).2 = (result y l).2

theorem eligibleRing {x y : Paid} {d w e f u : MachineState}
    {r : RawTable} {S : Loc → BitVec 256} {H : Hash} {p : Place}
    (lx : Launch x d w) (cx : RingCut x d w u) (ly : Launch y e f)
    (arr : Arrived y.t y.h f)
    (ex : Eligible r S H p x) (ey : Eligible r S H p y)
    (top : w.getMem 0x18f0 = f.getMem 0x18f0) :
    ∃ v, RingCut y e f v ∧ (result x .ht0).2.2 = (result y .ht0).2.2
~~~

Only the common place, CoeffAt, Scheduled and PublicAt clauses are
used. In particular no digest, secret or payment index equality is
assumed. The initial target equality is separate.

## Identify all search queries

Write Public p qs for ∀ q ∈ qs, PublicAt p q. Strengthen the list
conclusion of Traverse.together to include Public p rs, where rs is
only its output list. Keep the original heapAllowed too.

1. In [phaseAllowed](../../src/SignLogA5Packets2752.lean) strengthen
   treePacket by retaining the low-byte and kind calculations.
   TopHash.packet has one block. Its first word has low byte zero
   and hence differs from 3. Apply classify_mk. In classifyWords,
   the two exceptional public-key branches have clsK none. In the
   remaining branches a chain requires kind 0, excluded by the
   computed kind 1, 9 or 2. Thus cls = none. The packet's low byte
   is the first word's low byte by Physical.word_zero. This gives
   Direct for the first tip, the optional second tip and the join,
   respectively. The second tip uses extraLow after the actual
   first answer and makes no assumption about that answer.
2. For every one of these queries keep the original permission.
   At ht2, ht1, ht0 its address is respectively top, suffix, branch.
   For every z, row2752 q = some (.leaf z) contradicts the second
   conjunct of permission by disjointness of constructors. Hence
   Away z q, even at z = p.
3. As in the trail induction of SignLogA5Tagged2752, at each
   nonstopped configuration apply the strengthened phaseAllowed
   to its real witness. Split membership in the appended list.
   Equivalently for SeekStop use detPhases.reach as in Produced.last
   at every earlier index with its early field, and expand trail.
   This proves Public for the whole commonSeek list.
4. Strengthen OffersAt for the first seek by adjoining PublicAt for
   every preserved callback. Use Entry.callbackAllowed after composing
   the setup frame and the supplied frame. Its word-zero calculation
   in [LowerReturnPermit](../../src/SignLogLowerReturnPermit2752.lean)
   is 4 + 256 times the parent index plus a multiple of 4096.
   Thus DirectGate.offer applies with one block and byte 4. The
   permission gives Away as above. Pass this strengthened premise
   through first.frame.trans at each retry.
5. In [together](../../src/SignLogLowerReturnLoop2752.lean) use the
   trail result on failure. At a root join it to the singleton
   callback result. In the more case append the recursive result.
   This adds one list predicate and leaves the decreasing measure
   first.smaller unchanged. It covers every failed callback too.

It follows that for every q in rs, y.h q = H q = x.h q by ey and ex.
No analogous assertion is needed for the two builder lists.

## One layer

By ex and ey both places are p. Build CallSide as in section 2 of
ReaderUpperAcross2752. The parent digit and shifted position come
from req.fields and coords. The target at ht2 uses prior and top.
At ht1 and ht0 use Entry.target, inc and BitVec.eq_of_toNat_eq.
Use req.pad and req.cursor for the other fields.

Apply a.commonBuild lx x.h and b.commonBuild ly y.h. Let I,J be
the two Inputs and qs,us the respective lists. The proof of
[builderInputs](NonceBuilderInputs2752.md) uses just req and the
paid data, so applies verbatim to each Entry. Apply builderAcross
with these equations, the common tree from Entry.physicalTree and
the two CoeffAt and Scheduled clauses. The two Shared witnesses
then give I.triple = J.triple on f' < leaves l, k < 9, and the
two tree equations give I.tree = J.tree. Replace Shared l J by
Shared l I on the right physical output and both right model
outputs. Compose their memory equalities with the valid-domain
equations just proved. The high-bit bounds come from the left
Shared. No equality of Inputs as functions is required.

Use setupSeek for the two physical outputs, each with I, its own
hash and its own entry.counts. Use the strengthened together at
the left seek with x.h, H₀, shape_zero, links_zero, empty production
and zeroArchive. Keep tag, rs and models. Run the two left models
by ModelBuild.run. If tag is none, the left base result gives pc
and zero and its bound leaves 7000 steps. Apply base_zero using
four of these to contradict (flag x l).mp hit. Write tag = some G.

For each right model repeat the body of
[ModelBuild.run](../../src/SignLogLowerReturnModel2752.lean) with
the following changes.

* Unpack its prefix path and trace under y.h and its own builder
  with reindexed Shared. Apply setupSeek under y.h. Compose the
  Side from the left physical seek to the right physical seek
  (CallSide.atSeek) with the Side from the right physical seek to
  this model seek. Transitivity is componentwise on the five fields.
* Invoke models with this seek, caller and composed Side. Its
  FinishRun is under x.h. Keep the state V, frame and Won l I G V
  from result.1. Apply Issue.replay to its path and trace with
  y.h q = x.h q on rs. Concatenate the resulting right-hash
  suffix to the model setup and prefix. The list is us ++ rs.
  The cost bound is unchanged since replay keeps the length.
  The bound used in ModelBuild.run is
  5523 + 721000000 + 7000 = 721012523 ≤ CYCLE_LIMIT.
* Retain index, position, table and leaf exactly as in that proof,
  using the same composed frame. The conclusion here replaces
  the result field of ModelRun by Won l I G V. In particular no
  SelectedUpper y.h proof has been inferred by changing a hash.

Apply Won.shared at each base with itself. Apply it once to the
two chosen states at x.p, keeping the same pairs and SameCells.
Rewrite by place on the right. Construct Selected on all four
states as in ModelRun.selected. Its sole use of result is the
Won field, so the weakened right records suffice. At a base the
row equality is reflexive and cursor follows by cases on l.
At a chosen state the row follows by cases on l and cursor is
reflexive. Payment.selectedAcross in ReaderInstalledSelectedResult2752
at ddf80cc48 accepts two different lists, here qs ++ rs and us ++ rs.
It requires only equality within each base/chosen pair. Applying it
proves eligibleResult.

## All three layers

Invert cx, then its low and mid constructors. This gives the left
entries for ht0, ht1 and ht2. Each hit follows from search.tag and
one. Start the right Chain with top arr. Use Payment.search at
the incoming checkpoint given by Chain.facts. At ht2 use
eligibleResult with reflexive input equality. Its first projection
gives the right hit, hence Search.carry supplies the right handoff.
Build Chain.mid. Its input equality for ht1 is the second projection
of the same result. Repeat with ht1 to obtain Chain.low and the
input equality at ht0. Search and compare at ht0, then use
Search.carry to complete RingCut. The last second projection gives
the requested carry. This procedure needs no prior right success.
