# Crossing to a synthetic zero-base seek

This supplies the A5 comparison for ReaderNormalizedControl2752,
including owner zero. It assumes the isolated initializer, physical
row correspondence at the incoming cut and the old gate refill
equations. It needs neither a paid record nor a writer certificate
on the right. Use the construction on the current A5 image.
The value 722181 in Uniform2754WorkerThreeRebase §4 cannot be used
as its offer count. FreshCounters in SignLogA5Seek2752 gives
1150000. Using the two different values would contradict Held.number
already at the first seek.

## Initial interface

Use the namespace of SignLogA5Front2752 with the opens for
SignLogA5OfferPair, OwnerTables and Descriptors. For the initializer
provide these projections at the output seek b.

~~~lean
structure LocalSeek (p : Place) (y : ℕ) (b : MachineState) : Prop where
  start : ∃ S, SearchStart (height p) S b
  pos : OfferAt p b
  target : (b.getMem 0x18f0).toNat = y
  fresh : FreshCounters b
  counts : HasCounts b
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) b
  zeros : ∀ i, i < 8 * (height p).count →
    Signer.MenuChain.load b (Row2.dst .labels i) =
      Signer.MenuChain.zero
~~~

Here zero denotes the all-zero triple. Also take Stores.Menu.High
between the physical a and b, e.g. by preservation of the program
table above 0xff6000 as in ReaderPhysicalAcross. No constraint on
the inactive scratch bytes or equality of the capture degrees is
needed. For f : Front x d w y u z a b₀ consider LocalSeek x.p y b.
The control target is readTarget, not a sibling pointer.

1. Take G from start. Compare f.pair.first and G in lieu of the
   two fronts in ReaderPhysicalMixed. Use the two OfferAt facts
   to compare 4320 and 4328. For 0x18f0 use target and the left
   saved-word proof in Mixed with f.target. This gives OfferBase.
   Use SearchStart.installed on each and the remainder of
   ComparedSearch.initial to construct InitialPair. In particular
   neither equality of the incoming states nor a decoded message
   at b is an input.
2. Apply vacant to G and the second projection of the cursors.
   For Held take f.tables.1 and counts, the count and pad
   equations from f.fresh.1 and fresh, and reflexive frames.
   For descriptors use firstFixed G headers pos on the right.
   Apply startControl with G at x.p. Use G.ready.clear, its
   twin equation and the two vacant records exactly as in Mixed.
   Origins.empty uses the original f and its OrdinaryRows.
3. Replace MenuData.labels by separate load equations from the
   two initial banks to their current states. Specifically retain
   each of the three words of every Row2.dst .labels i below
   8*h.count, at offsets 0,8,16. At the initial states these
   equations are reflexive. Each lies in the labels interval
   by the arithmetic of SameLabels.move. Transport with the two
   KeptCopy.labels fields. Keep High and G.ready.parameters.digits
   using MenuData.move as before. These are all changes to the
   initial Seeking and its data moves. Keep the left
   OrdinaryRows and the initial right zeros separately.

## Exact suffix target

Use Back from Stores.OwnerOffer.Callback, ownerStop from Issue,
and let Z be the actual left physicalZeros at x.p, Z₀ the constant
zero pair. Assume the fixed public answers of ReaderPhysicalPublic
on its sufficient packet test Pub. For the deterministic projection
the following hypothesis suffices in addition.

    vectorAt x.p Z x.h = vectorAt x.p Z₀ g

Here g is a comparison suffix hash. The proof of this equation
below does not require answer agreement at all ordinary unrecorded
packets. With the preceding inputs prove

~~~lean
∃ i j n m, good x.h ownerStop (.leaf x.p) a i n ∧
  good g ownerStop (.leaf x.p) b j m ∧
  ((Back x.caller i 0 ∧ Back x.caller j 0 ∧
      n + 4 ≤ 666311421 ∧ m + 4 ≤ 666311421) ∨
   (Back x.caller i 1 ∧ Back x.caller j 1 ∧
      n + 84845 ≤ 666311421 ∧ m + 84845 ≤ 666311421))
~~~

Retain the successful pairedBook, left OwnerView and two Done
witnesses before forgetting them. The observation of both endpoints
then uses ReaderPhysicalPeer with no right Typed input. In either
branch both endpoints are first TreeExit states by ReaderPhysicalExit.
No writer is run on the synthetic state.

## Proof by the A5 traversal

Use ReaderPhysicalTraversal with the following precise substitutions.

* Drop Cross.right. Retain f, OfferBase, InitialPair.position,
  the two OfferAt proofs and G. The only use of the second front
  in Seeking.tip is menuParams, now supplied by G and Held.right.
  The two offer locations in tipReturn are obtained by OfferAt.move.
  There is no Preview or success hypothesis on the left.
* For quarterFill on the left use the actual rows as in
  ReaderPhysicalCold. On the right use zero for each of the
  operands. The index is 2*(4*o+2*i+j) or its successor, as in
  MenuData.loads. Transport each side's own loads to its Arm.
  Apply quarterRank separately with Z and Z₀. In atRankValue
  the two vector arguments can now be different expressions,
  compared by the displayed equality. Apply smallWalk and
  limbsUnique at step 7 to get root equality. Thus the original
  strong Paired is preserved. For a warm child take the actual
  left stored equation and live.root on the right. The same
  atRankValue calculation on the two mathematical quarter fills
  identifies this right load with its own zero-base root. Hence
  both ordered operands at the half are exact. Apply halfRank
  separately and the same vector comparison at step 7. The
  header, high bytes, flag tests, credit, insertions and cache
  frame calculations are unchanged. Apply the common public
  answer lemma at the tip root. All ranks used are legal by
  the high-table bounds at the corresponding rows, independently
  of any eventual return.
* In AcrossBudget keep good on the left as well as the right.
  AcrossWalk.physicalRun already has it. At retries retain both
  Back zero proofs in place of the two existential cuts, with
  debit 4 on each side. At success replace Typed on the right
  by Back one. To keep the left observations use the ordinary
  Origins.onHit on the same current head. All the existing left
  fields and left Typed proof are available from f and launch.
  Each prepend now uses goodTrans on both sides, preserving the
  same endpoints, prices and the stronger terminal facts.
* At a nonroot full frame use the equal limits and end pointers,
  then fullMiss twice for five steps and MissSite.dry twice for
  three. Keep the Back proofs before retryOfBack in heapMiss.
  The arithmetic is 5+3+4 = 12. At the indexed capacity failure
  keep the same Back proofs at the heapMiss reached via fullWalk.
  Neither argument invokes a second pass after failure.
* In Cross.offerPair use Roots.agree with the mixed OfferBase
  and Held. Both Ready proofs use the actual paired entries,
  station and count tables. Apply goodTotal separately with
  x.h and g. Rewrite the right response at this query to x.h
  by Pub as in ReaderPhysicalPublic. In OfferAgreement.paired
  retain response.casesAt before retryOfBack. The failed branch
  gives Back zero on both sides, including status four after
  dryRefused, exhausted count and the veto on pass zero. For
  success split Done.exit as in CallbackAt.selected. The selected
  case gives Back one. The other cases contradict x10 = 1,
  using Resume.src in the resume case. Keep both Done proofs
  and the ordinary hit argument on the left. Omit the invocation
  of second.pair.prepared.move, second.modelFields and the
  isolated bank at the end of Cross.offerPair. These construct
  right Typed only. In the continuation case use Held.move,
  the position comparison and the decreasing slot count exactly
  as there. Thus the outer reach induction and booking of 40
  steps per slot are unchanged.
* The remaining frames, joins, directory commits, scans and
  first-hit order use exactly the two descriptors, directory,
  roots, common public answers and the unchanged Paired fields
  as in Traversal. FreshCounters.amount on both sides gives
  identical initial allowances. Apply Reserve.initialRank using
  only f.pair.first and f.vacant.1, before the final weakening
  to CYCLE_LIMIT in initialBudget. This gives the two stated
  666311421 bounds.

## Avoiding an active-support induction in the machine proof

For a physical hash T = x.h define g to agree with T outside
the normalized top quarter requests. On those set

    g (ringQuery (packets p Z₀ i)) = T (ringQuery (packets p Z i)).

This is the override of ReaderPhysicalSaturation. Injectivity of
packets and Ring.unique make it single valued. By leafLabels and
the tuple equations it gives the required vector equality everywhere.
It preserves Pub since the changed packet has low byte 231. For
this particular g even the full chain replies agree at the paired
calls by induction from the two ordered top inputs. No completion
law is claimed for g.

Compare the deterministic normalized run under the ordinary
normalized block to the synthetic run under g. On an active trace
each normalized top quarter request is recorded by index and
the physical answer at the changed operands is the installed
reply by the attachment. Each recorded unary and half request
is unchanged by the override and is kept by the grant. The
remaining public requests use the direct equality. Thus the
ordinary finite trace replays to the *same states* at the right
start under g, including its successful exit. This direction
uses the known normalized path, never a guess of the physical
support. At an inactive place require the full block comparison
under change of base, including the quarter tuple and public
inputs, as in ReaderNormalizedControl §3. Then every normalized
prefix agrees. Alternatively replay a finite synthetic path
backwards when the complete physical comparison is given. These
applications use the external gate equations, not mere equality
of normalized projection bits.

## Connecting completed failures

At ringSplit in R9aPaymentSplit retain the actual occurrence of
f.receipts with its left good path from z. On failure retain its
49 cut before zeroCaller and the resulting owner-row equation.
The three possible owner callers are exactly the resume PCs of
TreeExit. On success the retained pre and post prefixes reach the
selected Back one. The new mixed prefix starts at a. Prepend
f.actualTrace from z and use exitUnique at z to identify its
left endpoint with the retained exit in either case. Hence the
right status equals the physical status. In particular a reached
owner zero cannot coexist with a normalized success. This supplies
the owner exclusion at the actual payment in ReaderMaskPlan.
Keep this conclusion through launchSplit and paidSplit while
their failure witnesses are still in scope. A detached FailedAt
record lacks the left prefix and should not be used to infer it.

The inputs from outside this argument are the initializer
projections, incoming carry and actual left row bank, the
installed-to-normalized comparison on the specified calls and
the isolated trace extraction. First exit uniqueness has no
hypothesis on acceptance by the mask.
