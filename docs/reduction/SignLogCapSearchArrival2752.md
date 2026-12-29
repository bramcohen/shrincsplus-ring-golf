# First boundary for the capped HT2 search

Read SignLogCapSearch2752 together with SignLogCapRun2752 and
SignLogCapWindow2752 at bf9400491, and SignLogCapMeeting2752 at
51c85db84. In the Offers namespace SearchFirst unfolds to FirstSearch
and Arrival unfolds to Arrives. The latter expansion only names the
predicate boundary. After combining these sources the adapter is
definitionally the identity. Use search_of *before* projecting to Search.
The unrelated Arrival for a root point has different arguments.

This note supplies the first-boundary part of the proof for the
concrete cuts, and its composition with the priced engine. Its local
inputs are the engine's state effects, prices and progress inequalities
in SignLogCapInduct2752. The first-boundary obligation is local to
individual instruction windows. It requires no strengthening of the
global induction measure.

## Two different stops

Write l = .ht2, P = parent l = .three, and

    B(u) = (u.pc = 0x5414 ∨ u.pc = 0x5338).
    G(u) = TargetStages.stop l u.

The two addresses in B are P.pc 55 and P.base. G instead tests the
stage success PC, stage miss PC or 0x136c. Retain all three of the
following facts for a search piece from s to t of length n.

    Prefix image h G s t n
    TracePrefix h G s t n qs
    Prefix image h B s t n

The same n works in all three. Keep also FixedSegment to equality at t,
Transfer, pad equality, and n ≤ b+o for the charged costs. Packing the
first two lines and the price gives Span. Existentially hiding n in
the third gives Arrival. The cut relation is then exactly Run in
SignLogCapRun2752. Do not ask that the endpoint avoid B. Only the
sources of executed steps avoid it. The zero-length piece is allowed
and has both reflexive prefixes and the empty trace.

These obligations follow even when the local cost proof already
contains slack. If a helper has only a price or a G-prefix, take its
ordinary Steps proof on the slice or return to the individual one-step
proofs. A G-prefix alone does not imply the B-prefix. A loose upper
bound on fuel is not a witness for the exact prefix length.

## Ordinary pieces and helper calls

Use the actual W of SignLogCapWindow2752. Its words are

    (image.code.drop 2645).take 1657,
    4·2645 = 0x3954,   0x3954 + 4·1657 = 0x5338.

Thus [0x3954,0x5338) is the word interval. The broader interval in
the introductory comment of that file cannot justify the boundary
argument. The HT2 block begins at offset 1398 and the first 259
words fit exactly. Use engine_W, or CodeAt.sub of window_self with
the two symbolic offsets. A premise demanding a CodeAt for the
entire CapEngine.engine includes the boundary and return code.
Restrict such a lemma to its actual instruction sublist by applying
its symRun or fetch proof at that sublist. Do not extend W.

For Steps W s n c t, lift supplies the real steps and both G proofs,
and arrive supplies the B proof. Internally slice_run lifts every
successful source fetch, and clear_boundary excludes both B words by
the strict upper bound. Steps.le_cycles gives n ≤ c. Apply
lift_span run span_here and cost weakening to get Span with zero
blocks and c ordinary. In a memory-preserving piece use run_kept.
In a writing piece include the following frame check at the local
store lemma, before discarding its footprint.

* x2 is unchanged. Protect 0xb2000, 0xb2010, the Safe words of
  SignRouteOfferFrame and also 0x18f8. The last is explicitly
  excluded from Safe. These facts give Transfer and pad equality.
* Use the aligned containing word for each 32-bit store. The packet
  and reply lie in [0x2000,0x2060). Frame writes are in the frame
  table from 0x92000 up to 0x92000+64·1024. Record, link and head
  writes are in the list allocation from 0xc0000 below 0xff6000.
  Each such interval misses all protected words. For a head use the
  end-of-capacity base and the label bound of the parent. For a
  tail link use record alignment and offset 28. These tests cover
  an append that terminates early as well as a successful one.

Instantiate Scan.Placed at 0x3c18, Append.Entry at 0x3c54 and
Append.Site at 0x3c78 on W. Their word offsets from 0x3954 are
177, 192 and 201 respectively. The lengths are 15, 9 and 13.
Each sublist equality is a closed word check. Link-register jumps
back to the main block are ordinary transitions included in the
same proof. A helper may jump directly to a boundary. This is
allowed because there is no fetch at its target inside that piece.

The following list specifies where to end the pieces.

* Full at engine word 175 jumps to 0x5414. Include the jump
  itself. The instruction at 0x5414 belongs to the outer loop.
* The indexed append failure uses the return offset 0x270 with
  link 0x51a4. This gives 0x5414 for overflow or an equal full
  value. Its ordinary success offset 0x2c instead returns to
  0x51d0. A deeper frame can return to 0x51a4 for twin handling.
* The indexed scan is called from 0x4fc4 with link 0x4fc8. A
  nonroot call returns to the ordinary compare. At the root an
  empty chain returns to 0x4ff8 for advance. A hit stores the
  next link address as CUR and returns to 0x4fdc, skipping the
  ordinary store of CUR. It is the address of the next pointer
  field that is saved, even when its contents are zero.
* Both orderings of a hit reach matched at word 115. The root
  branch there jumps to 0x5338. Stop immediately. A nonroot hit
  continues through the pair packet. Because x7 is zero, no
  batch entry needs a boundary proof in this walk.

For a concrete saved root seek, the seek branch and words 6..14
cost ten instructions. Range words 24..32 and the call cost ten.
With CUR nonzero the scan executes words 0,1,3,4,8,9 then 11..14
on a hit or 10 on an empty link. The hit uses at most five further
instructions for ordering and the root branch. The empty link uses
four for advance. Thus a resumed hit costs at most 35 and an empty
resume at most 31. A return from a fresh child starts with six
instructions at words 18..23 instead of the ten seek instructions,
and the zero CUR path adds three helper instructions, so the same
35 suffices for the root scan. This accounts for the saved-root
allowance A = 35. It does not include the callback.

## Hash steps

The tip ECALLs are engine words 95 and 111. The pair ECALL is word
128. For each word i, its source PC is 0x4f2c + 4i, below both B
addresses and above the stage stops. Use the existing packet proof
for x5 = 0, valid arguments, a single block and the real source
fetch. At source r put q = hashInput r and r' = writeHash r (h q).
Apply Prefix.hash twice with the separate non-stop proofs, and
TracePrefix.hash for G. The trace is [q] and length is one.
Use FixedSegment.hash with continuation next rfl, so the cost is
one block and zero ordinary. The stores in the reply buffer are
disjoint as above. These are all fields of Run for a hash step.
The second tip query uses the actual first reply, so sequence the
two calls with the intervening ordinary piece before forming the
combined trace.

## Composition

Set E.Run to Run h l, or prove that implication on each primitive
constructor and use Run.trans in the composite constructor.
Prefix.trans adds actual lengths. TracePrefix.trans appends the lists.
Span.thenSpan binds equality endpoints and adds the two fuel bounds.
Reassociate (b+o)+(c+d) to (b+c)+(o+d) by arithmetic. Transfer
composes in execution order and the second pad equality is followed
by the first. The B-prefix composes by the same Prefix.trans even
if its length was hidden. No nonempty next piece can start at B,
since its first source would violate clear_boundary or the hash PC
test. Concatenating these pieces is what excludes an earlier offer
or miss in a recursive child traversal.

Consequently the leaf, descend, scan, root and first-tip launch
witnesses in the abstract Engine can all carry Arrival. In each case
use the same intermediate states as in the price proof. The two
miss jumps and the matched root jump end their respective Run.
A resumed callback is outside Run. The abstract produce, climb,
reach and launch inductions already concatenate through E.trans,
so no separate induction over visited addresses is required.

## Stops and retries

Use the full invariant at the offer. In particular include positive
slots, mode zero, x4 = x6 = addr 1, the saved root link address and
the root bucket invariant. Inv in SignLogCapView alone quantifies
Saved only at nonroot frames. Store the root condition separately.
For each root child and each label maintain that the head and each
next pointer are zero or point to a record of this child bearing
that label. At a saved root the cursor is the address of the +28
link of a record of the partner child with the draw label. The draw
is already counted on its own side. A fresh scan selects the head
by the draw label. A resumed scan dereferences the saved link.
Both therefore give either advance or an in-range matching partner.
Appending to a bucket preserves this invariant by putting the new
record at the terminal zero pointer and giving it a zero successor.
Only use the postcondition on actual success. A failed append takes
the miss exit directly.

At a miss, Regs.ctrl gives Stop.ctrl. The PC is P.pc 55, so both
offer implications in Stop and Again.atOffer are impossible. At
an offer, the ordered pair of record pointers is in frames 2 and
3. The alignment and room for a record imply both Entry conditions.
Use trail_frames with R f x = Rec l f s x. Filled gives Cell and
the lower bound 0xc0000. Links gives the two successor facts by
extracting the halves at +16. For HT2 the heap is complete down to
frame depth nine. The row depth argument to trail_frames is eight, since its top
pair is already one edge below the root. Starting at frame 2 or 3 and taking r further
edges gives an index in [2^(r+1),2^(r+2)). Thus before the last
edge the frame is internal. This supplies the inner premise along
the selected path. Package the resulting top equality, trail and
lower bounds as in Tree.offer. This proves the conditional path
field even if it is only demanded for a nonvetoed offer.

For **every** Again h l u v use its fields, without assuming it was
produced by a particular priced derivation.

1. done.snapshot restores x4,x6,x7,x17,x18,x26,x27,x28 and the
   remaining snapshot registers. With mode zero next.pc is the
   seek PC 0x4f2c. next.ctrl, hash, src, len, dst restore the ports.
   next.pos restores the packet tree word from 0xb2008. Carry this
   control word through search and callback.
2. done.frame applies to all frame, record, bucket and triple words
   and to 0xb2008. They are outside [0xb2010,0xb2070), the callback
   buffer and output, and unequal to 0x18f8 and 0x2008. Thus the
   root cursor, link contents, counts, paths and labels are unchanged.
   The root demand path is the trivial one. This proves the new root
   Seek. The callback may change pad. Only the search segment needed
   pad equality, so do not impose that equality on Again.
3. At the first tip use Ready.count, giving slots = 1328199 > 0.
   Every search piece preserves this by Transfer.slots_eq. Preserve
   positivity at subsequent starts by Again.more. Now done.debit is
   subtraction of one from a positive 32-bit word. Apply
   BitVec.toNat_sub_of_le to obtain slots v + 1 = slots u. Positivity
   of the **old** count is needed to exclude modular wrap. A universal
   continuation proof cannot just cite the extra equality returned
   beside Again by one particular callback theorem.
4. All terms of Tree.blocks and all frame terms of Tree.ordinary
   are unchanged. Only 35·slots falls by 35. Thus Ψ v = Ψ u and
   Φ v + A = Φ u with A = 35. Include positivity in the engine's
   Seek, Ret and Offer predicates so search_of has exactly these
   continuation hypotheses.

## Remaining budgets and the ordered consumer

For a fixed leaf endpoint v take Start w to include LogHeap.First l v w.
This is a first tip, not a root seek. Install the root bucket invariant
from Ready.heap and Indexed.cleared. Read the initially empty frames
through Indexed.read. For HT2 the first tip is frame 512. The initial
launch takes its record to Ret at 256 or stops at miss. Use the
launch inequality with K retained on success. The parent induction
climbs from there. For subsequent starts use reach at the root.
Define T = total E = (height 1 + 2)·(D+K+M), using the engine's
constants, and use Budgeted E Start, namely

    (E.Seek 1 s or Start s),   Ψ s ≤ b,   Φ s + A + T ≤ o.

In the miss case take both remaining budgets zero. In the offer case,
for actual segment costs c,d and endpoint u, Reached gives

    c + Ψ u ≤ Ψ s,      d + Φ u ≤ Φ s + A.

Use left = Ψ u and rest = o−d. Then d ≤ o and d+rest = o.
For every Again successor v' the preceding retry equations imply

    Ψ v' ≤ left,    Φ v' + A + T ≤ Φ u + T ≤ rest.

These choices are simultaneous, made before quantifying over v'.
Retain Run's B-prefix beside Stop. This is precisely search_of and
hence FirstSearch with the same invariant.

For the FirstAfter initial budgets take b = Ψ w and o = Φ w + A + T.
The block bound is 2·101064. At zero counts use the sibling pairing
of the budget file. For equal capacities c the two triangular twin
sums total c(c−1) ≤ c². Exclude the two root children from this sum
and the root from the partner sum. Their replacement append term is
5120 times the root child capacity. In comparing with work **include**
the additional A+T. The available slack after charging the other
linear terms is at least

    464·101064 − 35·1328199 − 40 − (403 + 74·1023 + 13 + 18·8 + 6)
      = 330423.

For height 1 = 9 this permits 35 + 11·(D+K+M) ≤ 330423.
For example it suffices to have D+K+M ≤ 30035. This is the
numerical condition on the local cut prices. The weaker statement
fits without the reserve would not alone prove the initial budget.
In a proof with the local constants fixed, check this one inequality
after the symbolic sum, without expanding the installed memory.

Finally pair this result with Visits using Arrives.unique. Given
lengths n,m of the two B-prefixes, run both observations with fuel
max n m. At either endpoint B is true, so the remaining interpreter
returns that endpoint with zero additional steps. The observed pair
is simultaneously (u,n) and (t,m), hence the states agree. An offer
on the visit side rules out a miss on the priced side. Substitute
the common state before applying the two universal Again continuations.
For joint use the residual fuel left+rest and the span's actual
length j ≤ c+d, giving j+left+rest ≤ b+o. This is FirstSearch.ordered
and, after initial quantification, FirstAfter.ordered.

The argument is specific to the HT2 word interval. To reuse the
prefix construction for another layer, stop its slice at that
layer's own parent base. The wide HT2 slice contains earlier layers'
boundary words. Keep the pricing induction, the helper sublist checks
and the meeting argument in separate lemmas. The first-stop proof
then costs two one-step cases and one composition rule, independent
of the offer credit.
