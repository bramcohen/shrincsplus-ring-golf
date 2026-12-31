# Transferring a successful owner result across paid records

Use the A5 context of ReaderPhysicalMixed2752. The following
reduction needs a two-record row-copy lemma, stated explicitly
below. It does not require uniqueness of launches, cuts, first
seeks or chosen paid records.

## High memory

For arbitrary Front x d w y u s a b₀ and Front X D W Y U S A b,
Stores.Menu.High a b holds. No equality of the keys is needed here.

For any word address q with q.toNat ≥ 0xff6000 the left value is
x.entry.getMem q by composing the first seek's ready.retry, ring.keep
and x.scan.carry.high as in Front.commonTable with reflexive Held.
The right value is X.entry.getMem q by g.isolated and X.front.high.
Unfold Paid.entry and LogCap.tailEntry. For either sign input expand
initialState and remove the stack-pointer write by getMem_setReg.
Use getMem_foldl_writes as in InitialStateZero.lean, **stopping
before** removal of image data. The only two buffers have offsets
0 and 48 and length 32 each, by inputBuffers and the length of bytes.
Their rounded upper endpoints are 0 + 8·4 = 32 and 48 + 8·4 = 80.
Both are at most q.toNat and the two nonwrap checks are 40 and
88 below 2^64. Thus both words equal the word of the same withData
machine. In particular this does not set the actual program table
to zero. This proves High at every required address.

## A one-sided theorem

Fix x,X : Paid. Write carry x = (Payment.result x .ht0).2.2.
Assume X.p = x.p, carry X = carry x, a launch and RingCut for X,
and

    ∀ q, permitted (.leaf x.p) q → X.h q = x.h q.

Assume a comparison for the following starts. For a successful
ReturnedOffer of x take its own launch and cut. Let f and g be
the fronts obtained by firstSeeksWithRows on this launch and on
the given launch of X, with ready projections of the respective
cuts. The required comparison is

    SameLabels (height x.p).value.toNat a b

for f's physical seek a and g's model seek b. It suffices to have
the comparison for some such choices with their OrdinaryRows
certificates. In particular the comparison may use the left
ReturnedOffer. Requiring a preexisting ReturnedOffer for X would
make the result circular.

Under these hypotheses HasOffer x implies HasOffer X.

1. Fix a left witness out. Unpack its launch, cut and front f₀,
   retaining pre and post through its selection. For the new f use
   exactly this cut's nextReady. The entry u of f and f₀ is then
   identical, though their seek states need not be identified.
   For g use the right cut's nextReady. The ht0 output of each
   cut is determined by its payment. Transport the right height
   and OfferAt index by X.p = x.p. This rewrites the packet
   position by congruence of Packets.pos. No digest equality enters.
2. Apply ReaderPhysicalMixed to f,g using the two given equalities.
   Form Cross using these fronts, the second projection of
   startupBanksOfPaid X, the mixed OfferBase and InitialPair.position.
   Apply Live.progress with the actual left launch, the second
   projection of startupBanksOfPaid x and reflexivity of height.
   The preceding High lemma, the assumed SameLabels and the left
   OrdinaryRows now give the mixed initialBudget. Unpack the result
   as endpoints m,j, costs i,n, a physical prefix from a to m and
   a good suffix from b to j. Both use x.h.
3. Exclude the second disjunct of pairBudgetFor. As in
   ReturnedOffer.pairedHit, use PathWire.Selected.witness on
   out.offer and attach the head to get Typed at the selected left
   endpoint. Append packed to f₀.pre followed by pre and post. This
   gives a prefix from u to an issued endpoint. In the retry
   disjunct use ownerCut at m with its RetryCut. Append this tail
   to f.pre, the first seek prefix f.left and the physical prefix
   from a. Its endpoint satisfies the log PC test, hence is an
   endpoint of the same ownerStop. Apply sameOwnerEnd from u under
   x.h. After rewriting, log_not_issued contradicts issuance. This
   argument uses no prefix from a right-hand physical execution.
4. In the successful disjunct keep Typed j and
   n + 84845 ≤ CYCLE_LIMIT - 33688580. Open good at the suffix
   to obtain Prefix, a list qs, TracePrefix and permission of each
   member. Apply Issue.replay in SignLogTraceReplay2752.lean with
   h₁ = x.h and h₂ = X.h. For each membership apply the assumed
   equality to its permission. The theorem returns both prefixes
   under X.h at the same j,n,qs. Reassemble good with the original
   list and permission, rewriting the address by the place equality.
   Typed j has no hash parameter.
5. Concatenate g.jump and g.permittedRun with that suffix using
   goodTrans twice. The starting state is model X (carry X).
   The total length plus 84845 is at most

       1 + 33688579 + (CYCLE_LIMIT - 33688580) = CYCLE_LIMIT

   since 33688580 ≤ CYCLE_LIMIT. This is ModelRun X j. Apply
   ModelRun.won. The right cut's facts give Earlier X .ht0 and
   the last true flag. Expand the former as the two true flags at
   r3 and r2 and the latter as r1. In Stages.outcome the three
   if_pos rewrites and won give Sum.inr (). Apply ringSplit to
   the right launch and cut. Its FailedAt branch ends in the
   opposite Sum.inl, so the other branch gives HasOffer X. This
   uses the supplied cut directly. Equivalently for launchSplit
   with an arrival proof, the same FailedAt contradiction works.
   For the visit formulation, compose, Stages.compose_eval and
   X.started.result (launchVisit launch).1 identify the visit
   with this same outcome.

## Both directions and normalization

With launches and cuts for both payments and the row comparison
in either orientation, reverse the roles for the converse. Invert
the carry and place equalities, transport permission back along
place equality and reverse each hash equation. Use the actual
successful payment's own cut again. No part of the argument
substitutes the arbitrary supplied cut into a selected prefix.

For a fixed underlying h let the hashes be firstHash sk m h a
and firstHash sk M h A with arbitrary messages and digests.
Permission's first conjunct is unpackWord q.2 0 ≠ 3. Thus
firstHash_off on the right followed by the inverse on the left
is exactly the required equality. This also applies if one side
is h itself. With place equality and W21's upper carry and cut
comparison, the additional step needed here is the two-record
row comparison in section 2.5.3.2. The suffix argument cannot
supply those earlier labels.
