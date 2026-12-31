# Capped signer from tree entry to the first HT3 seek

Use the fixed reply function h of BootProof.Returned. This note
joins SignLogHT3HeapReturn2752 and SignLogHT3WalkReturn2752 to the
leaf code. The proof uses the ordinary repository sources at 7b85b1edf
including SignLogHT3SliceTrace2752. It works before any complete
branchwise signer SimRun is available. The fixed-hash witness retains
the ordered calls, the endpoint value and the price on the same path.

## Correct caller relation for both notes

A necessary adjustment to both walk notes is to parameterize the
**entry** of Launch.CallerFrame by the post-leaf state L. The walk
preserves that relation to L. From the original E = tailEntry sk m
to L use only

    Front E L := ∀ a, (a.toNat < 0x2000 ∨
      (0x6210 ≤ a.toNat ∧ a.toNat < 0x80000) ∨
      0xff6000 ≤ a.toNat) → L.getMem a = E.getMem a.

The coefficient and division buffers at 0x5000 and 0x4000 are leaf
scratch. Launch.CallerFrame E L would cover them because its middle
interval begins at 0x2060. Do not require that stronger statement.
Every Front address is a CallerAddr, so compose Front E L and
Launch.CallerFrame L t pointwise to obtain Front E t. The bank's
Live parameter may likewise be L while moving records.

Project at the end. The finite list of StartupWord is below 0x2000.
The bitmap intervals start at 0x58000 and 0x59000 and end below
0x80000. The high data tail is included by definition. The additional
Chosen interval [0x10000,0x40000), LOG = 0x58200, the boot span
[0x70010,0x710e0), and the two words 16 and 24 all lie in Front.
Thus the same four Chosen fields and all eight Returned fields
follow. A convenient adapter for a return theorem already stated
at L is to reuse its pc, hit, pair, stack, bounds and selected fields.
Compose its frame, words and span with Front. For log use either its
zero field or the projection and loader zero. When a theorem fixes
its entry syntactically to initialState, factor out its proof up to
the memory projections. Do not substitute L for an initialState
premise.

## Statement at seek

Let S = Signer.Entry.treeState E, ls = evalWithAnswerFn h (Top.leaves sk),
T = Top.triples ls and cut = either (the PCs 0x11cc and 0x1238).
There are states L,z, length n and prices b,o with

* HT3Return.Path h cut S z n (calls h (Top.leaves sk)) and a
  FixedSegment on the capped image for h from S to equality at z
  with b = 380723 and o ≤ 89047476. Also n ≤ 31226211.
* Front E L, Launch.CallerFrame L z, z.x2 = 0x18d0,
  TopCall.Saved z 0x1010 and z.x28 = addr 823.
* PendingOutputs z 823 and Mem.At (TopCombine.loc 0x5808 141) T 1
  rootShapes.1 rootShapes.2 false z x₀, with x₀ the two St.init
  states, STEP zero and empty queue.

L is the return of the actual leaf subroutine before ports. z is
at 0x5a3c, before the first descent. The later visit to the same PC
after one tip has different counts. No four-instruction caller from
E to S is included in this statement.

## Two generic lemmas for the fixed-hash simulation

For a legacy signer state s define X(s,k) by evaluating execute
Signer.image k s with h, and Q(s,k) by taking its ordered calls.
Use Uniform2752.Asked.calls for ordered lists. Relate its length to
the numeric Contest.calls by the pure and query_bind cases. An exact segment
of length k is characterized by X(s,k) having exit unfinished, state
t, cycles c and compressions b. Every LeafMark.Runs .sign witness
gives this by taking residual fuel zero. Retained.Trace suffices when
c,b are unimportant.

**Concatenation.** For an exact segment from s to t of length k,
Q(s,k+m) = Q(s,k) ++ Q(t,m). Prove this by induction on k,
generalizing s. At positive fuel a missing fetch, failed ordinary
step or terminal ECALL contradicts unfinished. A valid hash prepends
the identical hashInput s on both runs, with the identical successor
writeHash s (h (hashInput s)). In an ordinary step the map of
Execution.charge preserves calls. Apply the induction hypothesis
after inverting the unfinished exit of the charged result. This
also proves that the ordered calls of a length k exact run have
length ≤ b, since Query.blocks_pos holds for every hash. Two exact
runs from s at the same k have equal endpoint states, by applying
the state projection to X(s,k). The same observation identifies
their call lists without using any claim that equal outputs imply
equal queries.

**Transport and price.** Suppose in addition every proper source
along this execution satisfies HT3Clear.Inside. Induct on k again.
At a source use HT3Clear.fetch_eq to transfer its fetch to image.
The bounds 0x5808 ≤ PC < 0x621c exclude cut and 0x1010. For the
successor the Inside hypothesis is inherited by evaluating one step
followed by i steps at each i < k−1. The charge does not change the
state. At an ordinary step prepend the LivePath, Prefix.ordinary and
TracePrefix.ordinary constructors and a singleton Steps block in
FixedSegment.steps. At a valid hash prepend the corresponding three
hash constructors and FixedSegment.hash with the actual block
count. In the ordinary case the interpreter cycles include the
ordinary cost. In the hash case they include a nonnegative extra
charge which may be discarded by weakening. The base case is the
reflexive path and FixedSegment.next rfl. Thus we obtain Path with
length k, list Q(s,k), and FixedSegment to equality at t priced
by b,c. This deliberately charges the entire interpreter cycle
count as an upper bound on ordinary work. No 130-per-block rebate
is needed. Never deduce a price from Path alone.

Use this second lemma only once for the whole leaf subroutine.
HT3Builder.within supplies exactly the needed proper-source
hypothesis on the legacy execution, including the original link.
The code outside the tree interval need not agree. For the short
call, port and installer runs use Steps on a slice of the tree
interval and Route.lift or the same source-by-source construction.
All of those pieces have empty call lists and no blocks.

## The leaf call and output values

Unfold the four-instruction setup defining S. Its PC is 0x5808,
x1 is 0x1010, x2 is 0x18d0, x11 is zero and memory agrees with E.
ReadBuffer on the first 32 bytes of the signing loader gives sk.
The two words at 24 and 16 concatenated in that order are
sk.extractLsb' 128 128 = seed128 sk. This is the input calculation
of SignEntry2752.arguments, using only the initial memory, independent
of the text section.

Use TopCall.Code.call on the signer's entry code. Its four instructions
lead to a at 0x5e04, x1 = 0x5818, leaving the stack, tree index and
seed words unchanged. The link 0x1010 and zero tree index now occupy
0xb2000 and 0xb2008. Instantiate LeafAll.tree .sign at a with the
seed above. Its Runs and Returned give L, with PC 0x5818, same x2,
and the seven-step prologue followed by Groups. The saved control
words survive by Returned.frame, checking OutsideGroups .sign 0 at
both addresses, or by the dedicated caller link and index lemmas.
Use LeafAll.call_caller on the call and Returned and the memory
equality of S and E to obtain Front E L.

For each f < 412 apply HT3Coeff.returned to this very Returned.
Rewrite idealLeaf using HT3Coeff.leaf_eq h sk. Then use
HT3Coeff.triple_get, with the length from Top.leaves_shape, to
obtain Triple L f (T.getD f default). In particular these are the
triples in **leaf order**, before the heap's leafOf permutation.
This part uses the existing signer theorem with retained stores.
The keygen cycle count and keygen leaf entry are different.

## Recovering the exact call list

The equality of all triples alone would not identify a trace.
The following proof can be made cheaper by proving only ordered
**sublist** inclusion until the last line. For each fragment with
a Retained.Trace, carry that its ideal list is a sublist of Q at the
fragment length. An uninteresting gap contributes the empty sublist,
even when its Trace hides the block count. Combine by the concatenation
lemma and append of sublists. This avoids having to reopen every
ordinary selector proof. Use the actual endpoints of the fragments.

### PRF

For a Part at group g use TreeLeaf.run_group on the signer PRF site
with Part.ready, bound and key. Its postcondition forces the entire
ExecCost to be groupCost g. Close its SimRun at exactly
M = (groupCost g).steps. In the proof of close_sim in
SignLogHT3Route2752 take the pure continuation. After substituting
the postcondition the residual fuel M−c.steps is zero, so the
continuation is pure by execute at zero even though the next fetch
succeeds. Induction on the resulting ExecSim, following h at each
query_bind, gives equality of ordered calls. The PRF exit state
agrees with Part.prf by evaluation at M. Thus Q for this piece is
exactly the calls of TreeLeaf.queries (seed128 sk) g, which equal the
calls of coefsM (seed128 sk) 3 0 g. Indeed both sequence wirePrfHt
in increasing index order with the same grpCalls and the final
coefficient conversion is pure. This application needs no new
branchwise simulation of the signer.

### A chain

For each Chain q of the Via trace, assume the Inputs and Ends of
HT3Marks.chains. The start state of q.body is fixed by q.setupRun.
It satisfies AtMark using q.ready, Inputs.context and Inputs.initial,
with x = startOf (coefsOf n X) f d and es the already known endpoints.
Prove the following strengthening of HT3Marks.suffix by induction on r,
keeping f,d,es,h fixed and varying the current step k, state and x.
For k+r = LeafMark.last d the calls of Top.chain f d es k r x occur
as an ordered sublist of Q for length

    Fold.total (Retained.price d) k r + 15,

and the resulting state is the suffix's endpoint with the same
Retained.Range and marks. The base r = 0 is terminal and the ideal
list is empty. For a successor copy only the decomposition in
HT3Marks.round.

* prepare gives an exact trace to the packet state, length
  6 + (2 + Retained.extra d k). Keep its Context and Packet.
* In answer_packet retain the intermediate state u from header_tree.
  The steps to u are ordinary. Use the query equation of header_tree
  followed by Packet.query on ctx.baseReg, the step register, ctx.tree
  and k < 128. Thus hashInput u = Top.stepQuery f d k es x.
  The valid ECALL has that one call for length one. answer_run at
  h (hashInput u) is ordinary and finishes the 19-instruction piece.
  Concatenation exhibits the singleton at the desired position.
* The resulting register node is advance h f d k es x, namely
  chainNodeOf of that exact response. The two lengths add to
  Retained.price d k. Identify the result with the endpoint of the
  existing round by Trace.unique at that length. Use its next AtMark,
  and concatenate the induction hypothesis. calls_bind for Top.chain
  prepends exactly the query just found.

For k = 0 use Retained.prices and HT3Disclose.last_eq as in on_chain
to identify the length with LeafAll.instr .sign d. Align the endpoint
with q.body by uniqueness, and prepend q.setupRun. This is a proof
about the actual processed chain. It needs no expansion of the table
of per-step prices.

### Leaf, group and walk

Induct on Via as in HT3Marks.chains. At the next constructor use
from_table for the endpoint value. Apply the chain inclusion just
proved and recurse with Inputs.next and Ends.extend, appending the
last value of the evaluated chain to es. This is exactly the argument
to the second bind of Top.chains. The end constructor contributes
the empty list. To retain the exact length, give each constructor
the sum of its setup length 22+46·n and LeafAll.instr .sign d,
then append the tail length. The same recurrence occurs in all_chains.
Equivalently prove the result at the Fold.total of this summand
starting at d with 22−d terms, unfolding only a symbolic successor.

Now follow HT3Marks.run from its leaf_start and through all_chains
and dispatch, keeping the sublist alongside the existing runs.
The setup and dispatch are ordinary. Its result is the sublist for
Top.leafMarks (12g+j) (coefsOf (digits g) X) at length
leafSteps .sign g j. At the next level follow HT3Coeff.leaves,
using q.actual.next_leaf and table.next to keep the same X and move
the within-group index to j+1. The last leaf uses the existing
tailCost identity. In HT3Coeff.from_answers prepend LeafAll.convert,
which is ordinary. The table supplied by converted has X = joinAns
as, with as the actual evaluated PRF list. Match its terminal state
to Part.leaves at groupSteps .sign g by Trace.unique. Thus this
piece supplies, in increasing j order, the concatenated calls of
the group's leafMarks. Prepend the PRF inclusion for Part.prf.

For explicit bookkeeping put m(g) = min 12 (412−12g) and
K(g) = coefsOf (digits g) (HT3Coeff.number h (seed128 sk) g).
Use a list function F(g,j,r) with F(g,j,0) empty and

    F(g,j,r+1) =
      calls h (Top.leafMarks (12g+j) (K(g))) ++ F(g,j+1,r).

The ideal contribution of Part g is the PRF list followed by
F(g,0,m(g)). To prove the sum of these is the Top.walk trace,
start at the bind at i = 12g. refresh there gives coefsM, with
value K(g) by HT3Coeff.ideal. For j from 1 to m(g)−1 refresh
is pure on that same list. Induct on remaining leaves in the
group with an arbitrary continuing walk, stripping one leaf by
calls_bind. After m(g) leaves either g = 34 and no leaf remains,
or m(g) = 12 and the next refresh discards the previous list.
Induction on Groups, using Part.next, now appends precisely these
contributions. Prefix the seven ordinary prologue instructions
from Returned.trace. The total length is treeSteps .sign by
tree_prices. We have proved

    calls h (Top.leaves sk) <+ Q(a,31165283),

where <+ here denotes ordered sublist, allowing gaps.

Close the inclusion without any assumption on repeats. The left
length is 380723 by Top.leaves_calls. That theorem uses the numeric
Alias29.Contest.calls. Its equality to the length of Asked.calls
is the pure and query_bind induction of Uniform2752KeygenPrefix's
length_calls. The right length is at most the exact compression
count 380723 by the generic lemma. Hence the sublist is equality,
by induction on the sublist witness or List.Sublist.eq_of_length.
In particular every potential unexamined gap has contributed no
queries. This is stronger than checking that each query is common.

## Installing the heap without a keygen premise

Use TopCall.Code.ports on L to reach 0x583c in nine ordinary steps.
Instantiate HT3.Frames.run on the signer installer to get its Exit,
at most 60915 cycles and at most as many steps. Use actual short
subwindows at 0x5808 for the caller and 0x583c for installation.
For example transfer their CodeAt by HT3Clear.codeAt and use
CodeAt.sub on the slice starting at 0x5808. For the caller, if a
bundled Code also requests the offer suffix, place both subwindows
in the same slice. The transfer uses only the proper sources. In
particular the returned leaf PC is inside the full tree window.

Repeat the state-only part of Top2752InitialSeek.keygen_initial_seek
with the following replacements. Use base 0x5808, link 0x1010 and
the actual T. No equality of whole images or keygen seekAt premise
is needed.

1. Exit.kept transports the packet ports, x2 and x3. Exit.radix
   supplies x27. Ports.packet followed by the saved zero at 0xb2008
   gives the tree word. The installer writes only the frame table.
   Thus the saved link and the packet survive, x3 still points to
   the control block, and Exit.last gives 0x9edc0 = addr 823.
   The packet write at 0x2008, control write at 0xb2010 and table
   are outside CallerAddr. This gives Launch.CallerFrame L z.
2. For each j in 1..823 apply Exit.heap.readback. Use
   static_of_fields and fields_words with these readbacks. For each
   tip, leafOf_lt and leaf_keep transport its triple through the two
   ordinary runs, since all nine words lie between 0x80000 and
   0x92000. This constructs Ctx with Exit.start and Exit.batch.
3. Use Rep.init on each root shape. Its field premise follows from
   wf_nodes and fields_words. At frame 1 the zero STEP and CUR and
   both empty child lists give Cursor. The empty lists have no twins
   by structural induction, matching Exit.saved. Open uses its
   frame-one alternative. Exit.root gives x4 and Exit.pc gives
   0x583c+512 = 0x5a3c. These are precisely the At fields.
4. At each frame read offsets 48,52,56 as the two halves at 48 and
   the low half at 56, using frame_read. The installer equations
   give OUT = USED = outAt j and STOP = outAt j + 4·capacity j.
   Remove truncation by the output address bounds as in the initial
   seek proof. This yields PendingOutputs including the zero-width
   root.

## Prices and final join

The 34 full parts have (steps,cycles,blocks) =
(910276,2595559,11089) each. The short part has (215892,737535,3697).
These are HT3Coeff.full_cost and short_cost. Adding the seven-step
prologue gives (31165283,88986548,380723). The four instructions
from S to a, nine ports and at most 60915 installer instructions
add at most 60928 to both steps and cycles. This gives the stated
bounds (31226211,89047476,380723). Join the Paths by Path.trans,
and the fixed segments by bind at equality, retaining those very
same endpoints.

With the walk price of SignLogHT3WalkReturn2752 the combined
allowances are 499863 blocks and 4196877814 ordinary cycles, both
inside 609051 and 4408522852. Bind the direct picked or retry path
at z and compose the two caller relations as above. Path.priced
then supplies 4416094483 for the successful trace. The calls
concatenate by the bind equation of root scanFull and evaluation of
its first argument. Use common on that exact list. If extracting
the walk from a SimRun, apply path_of_sim to the whole walk ending
at 0x1010, including the failure exit in its universal termination
premise. It cannot be applied with the first seek as its terminal
PC. The fixed-hash leaf argument avoids that requirement.

For transcription separate the generic exact-run lemmas, PRF closure,
round inclusion, the four recursive list compositions, and ordinary
installer projection. All control-flow inductions use symbolic fuel
or existing traces. Only the three prices and the closed subwindows
need concrete evaluation. No unfolding of a 31-million-step execution
is involved.
