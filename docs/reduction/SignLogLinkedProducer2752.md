# Closing the physical producer at the selected return

This is the construction of Offer and Producer at 4075861af on the
successful *physical* continuation. It uses the A5 history at 2d983209f.
The quantifier is over actual reached callbacks in the paid interval of
[Cap issuance](SignLogCapIssuance2752.md). A callback state satisfying
just a ready predicate is insufficient. We refine the history induction
before taking any existential witnesses out of Typed. No correctness
premise on the verifier or on a simulated sign response is used.

## Exact first projection

In the A5 namespace, with the variables of Front.offerPair, the first
lemma has the following conclusion. Use the opens of SignLogA5OfferPair
and PathWire.Selected. The integer y here is the incoming target, i
is the physical callback return. The caller is x.caller.

```lean
theorem Front.physicalOffer (f : Front x d w y u z a b)
    (launch : Launch x d w) (k : Held a b s t) (p : Roots h c s t)
    (reads : OfferReads x s) (dn : Done x.caller s i (x.h (query s)))
    (hit : i.getReg .x10 = 1) :
    Offer s i (profile x.p) x.rowIndex x.h x.r
```

Take ls = (p.agree f.pair.offer k).1, the physical pair. The first
eight projections are (f.saved launch).menu k.left, f.header k.left,
dn, hit, ls, reads.links, reads.menu, reads.small. For ok take

```lean
(f.sources launch (f.ringFields (profile x.p)) k.left
  (reads.bounds.opening (k.lh.next f.choicesAtSeek))).ranges (x.h (query s))
```

The salt at a is f.salt.seek f.pair.first.storage. Apply the two
equalities of k.left.salt to its lo and hi in that order. This uses
only the left projections. In particular no startup bound on x.v at
0x800000 is needed. For a single trace take the first and second
occupied entries individually for ls and use the same two frames
instead of k. In the paired proof use this lemma inside the select arm
of Front.offerPair after applying select to the actual Done and hit
proofs. In the single physical proof derive reads as below.

There are two different remaining budgets. With j previously paid
visits, the AttachedEntry equation is paidWord + x.k = 26 where
x.k = 26−(j+1). The capped control has 15−(j+1) left. The stored word
is j+1 in both descriptions. Only x.n = 2^25−(x.i+1) enters x.r.
Unfold LogCap.saltAt and remFuel at that n as in firstSeeks. Thus the
witness's salt is the salt of selected_result without identifying the
two budgets.

## Strengthen the generating histories, not the return predicate

Use the following simultaneous induction on the *executed* steps
between the scan and selection. All indices of maps below include the
current invocation. An address can be allocated again on the next
attempt. The induction stores finite proofs, so choosing a witness at
one time does not require the machine to save the entire old memory.

* For each completed record below END store its local index, the value
  words and its creation. Creation is either a leaf computation with
  nonce and complete inputs, or two earlier child pointers with their
  creation proofs, successful parent comparison, packet and reply.
  Preserve the two links separately from the mutable twin flags.
  A cache entry has a partial state until its completion word is set.
  A suspended cursor holds offsets into the actual lists and the
  ordered pair it is testing. Index the saved copy by its rebased
  address. For each revealed position keep the relevant child pointer,
  opposite pointer and the state at the read.
* Keep the chosen leaf's mark array as an equality of complete words
  for every written slot, not merely a bound. Keep the successful
  callback's ordered input, full answer and rank decomposition through
  its reveal. For each completed path keep its actual Stage and
  LowerSiblings. Accumulate a Span on the path region and a HeadFrame
  since the last handoff, and a frame on the currently live mark bank.
  Save the exact copied field values before reusing a bank.
* At the top, synchronize keygen and signing by the common register
  induction in [Signer visit §2](Uniform2754WorkerThreeSignerVisit.md).
  Both begin with the same key, hash and tree inputs. Induct on the
  two program counters with the signing-only stores as stuttering
  steps. Each common load is in the common input or a previously
  synchronized write. Hence the next branch, request, response and
  pointer agree. Save both ordered top children Y and the equation
  pk = evalWithAnswerFn h (Pk.root Y). For each copied nonroot pointer
  replace its old address by the image in the copy map. Induction on
  the copy index preserves the value and replaces each link by the
  image of its actual target, by [Signer slots §2](Uniform2754WorkerThreeSignerSlots.md).
  Retain the two opposite tokens and quotients with Y.

Here are the induction steps for this strengthening. The instruction
boundaries and register names are those of
[Selection §§2–5](Uniform2754WorkerThreeSelection.md).

1. At a new call the occupied interval is empty. At a tip append the
   index is (END−START)/32. The HT tip reads the three stored endpoints
   at 0x80000+72·leaf, with the high bits and this index as nonce.
   For HT1,2 retain also the second call on the first answer, low
   40 header bits with the kind changed and zero tail. Save the final
   projected value, nonce and zero right word. For an owner tip, see
   the menu induction below. In either case all fields are in place
   before advancing END by 32. The later duplicate comparison changes
   flags and cannot change creation. A failed search need not finish
   populating unoccupied slots.
2. At a join, the two cursor pointers are below the corresponding
   ends. A bucket hit compares equal labels by the insertion bucket,
   and a scanned hit by the successful equality branch. The computed
   label for modulus M is the residue of the low 120 bits. At a
   119-bit tip its parent modulus is 1. For a non-power-of-two modulus
   the intermediate sum is bounded by 130·(2^56−1)+130 < 2^64.
   For a power of two the discarded multiple vanishes. Thus either
   hit certifies the exact parent residue equality. At depth t, node
   j, write s' = j−2^t. The first word at a nonroot join is
   512+l·2^12+s'·2^16+(H−1−t)·2^28 for HT or
   1536+s'·2^16+(H−1−t)·2^28 for owner of height H. The second is
   tree or position, the next four are the child values in order and
   the last two zero. Both L,R stores use the same pointers as the
   loads. This creates the parent proof. Reuse follows the stored
   pair of links without appending or assuming new hash answers.
   Restoring a suspended cursor preserves all completed entries.
   Filtering moves pointers to earlier positions only, so each source
   is read before it can be overwritten. It preserves the creation at
   the pointed-to record.
3. At a root keep the two matched children directly, before any
   callback. The top match is modulo 2^19. At every lower root retain
   the actual callback packet. A nonaccepting resume keeps the occupied
   prefixes, updates the cursor and continues the induction. A successful
   return chooses this pair and the incoming target. Descend its stored
   links according to the selected index. The two children at each
   internal node belong to the ordered child lists by construction.
   This gives Linked and Siblings, since each value was projected below
   131·2^120. The designated leaf contains the actual nonce and the
   adjacent leaf its opposite label. On HT3 use the copy map. On the
   other three paths retain the pairs in the Stage before using the
   memory for another tree.
4. For the owner, the zeroed completion words start the induction for
   that owner invocation. A quarter miss computes its pair from the
   two row-two zeros and its nonce. Each unary decrement stores the
   next value with its full projection. A half miss first saves the
   two quarter links, including on quarter hits, then forms its pair
   and unary run. A hit uses the completed record at the same index.
   Only the completed prefix can be hit. In particular +56 authorizes
   a hit, whereas +48 and +52 alone are links. At the tip save the
   two half pointers at +16,+20 even on hits. At 0x6fbc the request
   uses those two complete half zeros. The projected owner tip and
   these links are stored at the occupied root of this menu. The
   opposite half and quarter marks at the requested depths are below
   131·2^121 by their projections. The chosen quarter has index below
   5 by the quarter loop. The exact index and link recurrences are in
   [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md). This gives
   MenuLinks and menuBounds, and hence all four fields of OfferReads
   at the selected s. For the half literal at degree zero use the
   complete zero itself.
5. For each lower HT bank, while the requested leaf is being generated
   induct on (column,step) in lexicographic order. The slot index is
   width·column+step, address 0x800000+0x10000·l+24·slot. In
   LowerLeafRound the zero difference branch saves x13,x14,x15 at
   offsets 0,8,16. When the difference is nonzero, ptr stays at slot zero but
   there is no mark store. The implication in unaffected is then
   vacuous, so even slot zero is preserved. At difference zero use
   the strict slot inequality for all previously written words. For
   the final endpoint use the column exit store at width−1. At a new column all its folded
   dependencies are among completed columns. For HT3 substitute the
   split low and high bank at 945·leaf plus offset 0 or 43·c−1,
   and its shortened first column. These recurrences are the forward
   computation of [Upper inputs §§2–3](Uniform2754WorkerThreeUpperInputs.md).
   Store the concrete labels in the induction, so each reveal read is
   equality with the computed cut. The bounds follow by projection.
   On transfer to the next HT call the reveal copies the preceding
   higher layer, at 112,91,69 in that order. The last HT0 bank remains
   live. Its 21·54 triples end at 0x800000+24·1134, within the first
   bank. The high frame of handHigh and the final jump, followed by
   traced.high in firstSeeks, preserves every word. At the initial
   seek use Front.held. A move uses OwnerWalk.held. A callback resume
   uses Held.move with Preserved.callback on both sides as in
   Front.offerPair. All three steps preserve OwnerInputs and every
   word at least 0x800000 on the physical side. Thus the equality
   at the actual hit is to the **physical HT0 leaf**, including when
   the search resumed several times. No normalized-bank equality is
   implied.

These cases follow the executed prefix, irrespective of the length of
an unvisited continuation. At a veto, miss or retry abandon the local
map, retaining only the still-live top copy, input and retry frames.
No leaf, label or target of an abandoned visit is imported into the
next successful visit. This is why an arbitrary earlier successful
call with the same output value would not do.

## Deriving the producer for every Tail

At the end of A5.history retain pr exactly as constructed from the
three actual handedStep witnesses a2,a1,a0. Retain slots2,slots1,slots0
and launch.siblings, and the creation maps of those stages. Do this
before projecting to Front.trail. Its existential alone does not say
that every representation of pr has these properties.

Let prI be pr.move through the span from z to a (first.storage), a to s
(k.left), s to i (dn.path_span). Thus prI.earlier.topIn, lowerIn,
pairs and all three path outputs are unchanged by definition. Put
r = x.rowIndex and ps = x.paths s **at s**. Construct back as in
Selected.witness and extract the actual path Output o ending at v
from back.opening. Form W = prI.earlier.complete o. Its Bounded proof
is by cases on W.Source. At top use launch.siblings. At a lower source
split l and use slots2, slots1 or slots0 respectively. At owner rewrite
ownerNode_callback dn back.trail (reads.links.separated ls) and apply
reads.small. Thus the source in every case is a node of the selected
subtree, with the creation proof at that very pointer.

For use in Lean the new general lemma, in the namespaces of
SignPathOwner, has the following target. Here e : Earlier p i and
o : OwnerPath.Output (owner (key p)) r (ownerStart (key p)) ps i v.

```lean
∀ (bd : (e.complete o).Bounded) (zv : ZeroPads v)
  (path : Path (key p)), Selected.Tail (key p) r ps i path →
  ∀ j, ∃ a, ∃ ha : (e.complete o).Source j a,
    path j = Wire.pathField (key p) j (value a.1 a.2) (bd j a ha)
```

Obtain path' and spec by Walk.triples bd zv. For each j rewrite the
Tail equation by afterPath o (total _) at 144+j.val. Its left side
is now the same triple as (spec j).1. Fin.ext gives path j = path' j.
Rewrite and take (spec j).2. Use OwnerCodec.pads o with the zero pads
transported through the same spans for zv. This proves the universal
Tail quantifier of Producer even when Selected.stored chose a different
proof of the bounds. The unique source *position* is determined by
35−j.val in the disjoint consecutive strips, so no uniqueness of the
sibling value is required.

For the head apply HeadTrail.nonce_value, other_value and carry_value
to the preserved trail and launch.blank. Use HeadTrail.readNonce and
readCarry at the original states. The saved opposite quotient is at
5008+off,5016+off in d. For the marks use the copied equalities in
step 5, the HT0 read 54·j+53−decoded b j at s, the selected menu links,
and the earlier ring copy. The ring copy follows by induction on the
stored row, with the chosen site doubled and the new bit added before
reduction, the opposite site using its negation. In each chain the
capture at the requested remaining degree occurs before that degree's
decrement. Thus the highest guard is the seed literal if the cut is
35, the 135 projection at 34 and the ordinary projection below. The
only indices replaced by OwnerFinish.expected are 2,3,48..68,138. All
others below 144 are the preserved triples.

Now define P l and D l by the retained successful offers, with P 0 at
the current owner hit and P 1,2,3 at the HT0,1,2 hits respectively.
These are witnesses, not inputs to the induction. The verifier equality
at each cut follows by [the four-cut calculation](SignLogSelectedWitness2752.md)
with the following identifications.

* At an ordinary turn take the opposite child from W.Source and the
  current child from its parent's two links. Step 2 supplied their
  common residue. path_roundtrip restores the entire opposite child.
  On the nondividing branch the low part is M·floor((t mod B)/M)
  plus (t mod B) mod M, strictly below B=2^120. The high digit is
  floor(t/B)<131. Thus Sibling.Good holds as well. The computed header
  is step 2's parent header, including the offset for a short path.
  The final order-only edge returns the recorded P without a hash.
* The stored callback target is the preceding path's opposite tip
  modulo the layer divisor. The successful draw and verifier use
  exactly the ordered P and the same leaf and tree. The division and
  rank recurrence therefore give D, and the coverage mask passed on
  this very draw. The stored carry quotient and this remainder restore
  that opposite tip. Column induction from the cuts of step 5 restores
  the endpoints and step 1's actual tip, including both calls when
  needed. This proves the screen and lower equations.
* At the final top pair use the saved side and its opposite token.
  Write the opposite high part as 5(75723·Q+token)+ρ with ρ<5.
  The saved low match and the residue of the common key from the initial synchronization
  restore that low part and ρ respectively. The restored value is
  the opposite child, so the strict bound passes. The ordered Y gives
  the same key by the three calls. This proves the root equation.

Hence the chosen P,D work for **each** Tail of this reached Offer.
The proof uses the creation and copy invariants above in the trace
construction, not an inference from Offer alone. Its Lean transcription
must insert these invariants at the indicated constructors before
applying the projection to the budget or Typed.
