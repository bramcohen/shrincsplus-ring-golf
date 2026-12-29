# Keeping the abstract heap through the signer batch at 2,752

## Goal

Work on the code suffix J of SignLogHT3AbstractRoot2752, with the
transferred Matched.Blocks and TopCall.Code. At the first seek assume
the initial At of first_priced on triples T, PendingOutputs through
823, x28 = addr 823, Saved for 0x1010, x2 = 0x18d0 and CallerFrame E. Here T denotes
the list of triples itself. We want a SimRun of fullPass T ending at
PC 0x1010 for every answer. On some (a,c) require flag one, preserved
caller memory and stack, chosen record pointers with readable sources,
and TopCall.pair equal to the narrowing of (a.val,c.val). This form
does not require a root_narrow premise for inconsistent oracle answers.
After closing the simulation as in SignLogHT3SliceTrace2752, apply
root_narrow only to the answer at the specified hash. This supplies
Success as in SignLogHT3AbstractRoot2752.

## Physical records from abstract indices

For any frame k represented by Node with entry count m, listStart and
listEnd are the base and base + 32m, respectively. The bound on m is
at most twice capacity, including the tips where it is five. By out_eq
and out_facts, addresses through the end fit in 24 bits. An InList
pointer has the form slotAt k r with r < m by its natural address and
the whole-record inequality. Conversely every such r gives InList.
These statements use only frame words and arithmetic.

For a join add the premise that each entry's li and ri are below the
respective child lengths. Node.slots gives both 32-bit halves of the
link word as the natural values of the corresponding child slot
addresses. Extracting either pointer therefore gives the slot itself
by width extension and the 24-bit bound. Apply the converse above to
the child. This proves Records at the join. All nonroot Node facts
give Lists by alignment and the same address bounds.

## First pass

Use fill_run with visit_priced for both subtrees as in root_priced,
including its fuel rewrite by fillP_succ. Before deciding, strengthen
the simulation by SimRun.inv with fillP_indices at the *same* fuel,
using nextP_indices and the initially empty Indexed subtrees. The
latter follow by shape induction with vacuous entry and queue bounds.
The existing firstPass_indices alone drops the picked case by reducing
its predicate to True. Keep HalfIndexed and both Rep proofs at the
decision instead.

Induct on each represented shape. At a tip obtain its Node. At a join
retain its Node and both child representations, with the two index
inequalities for each entry from Indexed. The child tops are 2k and
2k+1 by Wf. By root_covers these statements cover frames 2 through 823.
Use the physical record argument to obtain Lists and Records.
FillOut preserves x2 and x3 and leaves memory outside the two Touch
sets and the root cursor unchanged. This includes the saved word at
0xb2000, the caller region and all pending OUT, USED and STOP words.
The separation calculation is below.

At an untwinned offer the queue head is in bounds by HalfIndexed.
The two register equations in the offer branch of root_priced give
the exact slot addresses. Retain them before weakening to Fits. The
setPC leaves both pointers and memory unchanged. Apply the converse
InList calculation to each side and node_slot with pick_val as in
root_priced. This gives the direct Terminal and both membership facts.
Run Code.accept as in the suffix note.

At exhaustion or a twinned offer retain both Rep proofs and HalfIndexed.
The exit steps of root_priced give seek at frame 823 in mode one.
Transport the representations over the memory equality, use
descending_start for the flattened snapshot A, and obtain Env from
Ctx and PendingOutputs, transporting mode-independent fields through
the restart. The last-frame pointer follows from the initial x28 equation
since x28 is outside visitRegs and the restart copies it into x4. The child indices for all joins survive flattening since the
two subtrees are disjoint and each node occurs once. More explicitly,
induct on a shape with a disjoint outside heap. A tip writes just its
own entries. At a join, the other child's writes and the parent write
are outside each child's node set, so both child top entries are
unchanged when the parent is inserted. Apply Indexed at the parent
and the induction hypotheses below it.

## Descent invariant

At pending frame j, keep the following facts, where H is the current heap.

* Descending s A H j, FinishedFrames s H j, Env s T j and
  PendingOutputs s j hold. Saved, x2 and CallerFrame persist.
* At j ≥ 2, PC is loc b 141, x4 = addr j and x7 = 1. At j = 1,
  PC is loc b 318, x4 = addr 1 and x7 = 2.
* For every join k from 2 to 411, every entry of (H k).es has both
  indices below the corresponding current child lengths.

Initially H = A and FinishedFrames.empty applies. Each batchNode changes
only j and extends its entry list by batchNode_completed. Thus bounds
at all other joins persist by monotonicity, including the parent of j.

For 412 ≤ j ≤ 823 use tip_batch_counted with Descending.tip. Keep the
COMPLETE and OUT equations from this stronger theorem. TipDone.finished
uses both to advance FinishedFrames. TipDone.descending uses the
Completed witness obtained by SimRun.inv. The other fields follow from
TipDone and output and caller separation. There is no index condition
on the entries of a tip.

For 2 ≤ j < 412 let L and R be the two child NodeB values. Split each
entry list at done into take and drop. Use the two takes as K.X and
K.Y and the drops as K.tX and K.tY. FinishedFrame.bound makes the take
lengths exactly the two done counts. Its kid, complete and bound fields
supply the child facts of HeldW after take_append_drop. Descending.join
supplies the current Node, CursorB and draw bound. Consequently
complete_w_bound simulates precisely the moreB of batchNode, including
its fuel. Attach runB_indices before binding to the use phase. Old
entries already have bounded indices. The added entries have PairOk
in the two takes, hence bounded indices in the full child lists. The
result F therefore satisfies SmallLR because the two child lists fit
in memory.

LoopOutW keeps the other frames, including the two child Kids, and the
current output initialization. Build JoinAt1 at loc b 300, weakening
the parent Node capacity from capAt j to twice capacity and restricting
Env to j-1. Use frame_read for OUT, USED and STOP. The mode here is
one. Apply use_entry1 followed by use_finish. Retain EntryOut.comb.head.comp
before weakening to JoinOut. The last filter writes only USED and the
output array, so it preserves the aligned word at frame offset 40,
whose high half is COMPLETE. Convert Head.comp with frame_read to get

    compOf t j = (lists j).toNat + 32 * F.length.

The final Kid comes from JoinDone. CombAt.pre gives F as a prefix of
the final entries and fcap gives its capacity bound. Together these
prove FinishedFrame for the new heap value, whose done is F.length.
Use FinishedFrames.advance, Descending.advance and batchNode_completed.
For Env at j-1 use CombAt.env and Env.keep across the final filter,
including the buffer word at 0x2008, preserved by that filter.

The second phase maintains index bounds by induction on the list in
useB. Every pair in the take of pairsB comes from the two Kids' usable
arrays, so both coordinates are valid by Kid.idx. A hit on findIdx?
adds no entry. On a miss askB copies those two coordinates into the
new entry for every answer. Starting from F gives the desired result.
Filtering by loneB only changes the usable array. This reasoning is
a PathInv and needs no consistency hypothesis on answers.

The last branch at j = 2 transfers to combine at 318 in mode two.
Every larger j transfers to seek at 141 in mode one by seek_pc.
In both cases x4 names j-1. This completes the descending induction.

## Separation and price

The equalities next_list_eq and out_eq give a stride of 72 times
capacity. Frames 0 and 1 have zero capacity.
For indices 2 through 823 capacity is bounded by bnd. Summation and
bnd_total thus bound every allocation endpoint by

    0xc0000 + 72 * 117080 = 9216192 < 0xff6000.

The interval begins above the saved link. The frame table is between
0x92000 and 0x92000 + 64 · 824, below the link. The hash buffer is
[0x2000,0x2060), disjoint from CallerAddr. For the current frame the
possible changes are the buffer, its frame words, its list before OUT
and its array ending at OUT + 4 · capacity. For earlier frames use
out_before_lists to place their slots below the current list. For
later frames use the same lemma in the opposite order to place their
lists above the current output end. Frame header words of distinct
frames are separated by the stride 64, with each access contained in
one frame. These inequalities imply the memory premises of the two
advance lemmas, OutputStart.copy and caller preservation. For register
preservation x2 and x3 are outside visitRegs, entryRegs and the final
filter's register set.

At j = 1 apply the record argument to FinishedFrames and the index
invariant. Env supplies Static and x6. RootSearch.layout identifies
the root search. On a hit apply the recovery suffix proof. On a miss
rootPick_none_iff gives the failed search, combine_root reaches the
miss Terminal, and Code.finish returns to 0x1010. Only the PC field
is needed on this branch.

For the SimRun allowance use the sum over the pending interval of
641 for each tip, and for each join j use

    completeSteps j + 11 + capacity(2j) · (capacity(2j+1) + 1) · turnB j
      + 8 · capacity j + 10.

This dominates turns at zero by the two Kid.size bounds. Induct on
the symbolic number of pending nodes and split off the last summand.
No evaluation of the sum is needed. Bound the root separately by
the combine_root allowance plus ten. The operational path bound in
SignLogHT3AbstractRoot2752 controls the reported step count.

## Lean cost design

Separate memory separation, abstract index extension, the two phases
of one join, and the descending induction. Keep A, H, the lists and
the continuation symbolic. Use monotone sums and bnd_total for the
endpoint estimate. Use PathInv for index updates before SimRun.bind,
and unfold batchDown only at a variable successor. Avoid reducing the
two concrete root shapes or checking any 822-row table.
