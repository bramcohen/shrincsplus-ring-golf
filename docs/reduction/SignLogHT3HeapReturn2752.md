# Connecting both HT3 outcomes to the capped boot frame

This is a paper proof of the search correspondence. Use Top2752Scan,
Top2752Recovery and Top2752ScanRep at 127e2c0807, the layer 3 top
variant of generators/ht3_image_2752.py, and the two suffix and trace
notes SignLogHT3AbstractRoot2752 and SignLogHT3SliceTrace2752 at
dceb2574f4. The target is SignLogIndexedBootProof2752, before
Returned.boot. All evaluations below use one fixed reply function h.
Keep the message arbitrary.

## Interface and proof split

Let E be tailEntry, S its treeState, b = 0x5808, and suppose evaluation
of root scanFull sk is some p. Use the following inputs from the other
parts of the startup proof.

* The leaf builder from S implements leaves sk with its actual queries,
  saves the link 0x1010 and tree identifier zero, and leaves the triples
  for T = triples (eval h (leaves sk)) in memory. Keep its live prefix,
  caller preservation and stack x2 = 0x18d0. Stop after the frame setup
  before the first seek, or split the launch at this point. Do not start
  an empty abstract heap after a launch that has already inserted a tip.
* Use the independent bound on the path from S to the first return.
  One sufficient input is the FixedSegment to TopBack with allowances
  609051 and 4408522852 as in W9's price argument. Only the final PC
  field of TopBack is needed for the length comparison. Equivalently
  supply the numerical path bound in the last section. Keep this
  premise independent of Returned to avoid circularity.

Given these inputs the successful evaluation supplies a tree t with
BootProof.Returned sk m h p t. Here is the intermediate theorem that
does the work. From the first seek, reach one of W9's two suffix
entries by a finite path, with exactly the calls of fullPass T and
with the value equation for p. Preserve the common register and
memory conditions below. For retry use the exact heap evaluated by
batchDown, even if the first matching usable pair is far into the lists.
For picked provide Terminal directly. This construction does not use
a price theorem, a bound on the number of steps or any assumption
that the hash has distinct outputs.

Carry a path as a relation between states indexed by a list of queries
and a natural length. Its constructors are reflexivity, successful
ordinary step and valid mode-zero hash step with response h applied
to the actual packet. All sources must avoid 0x11cc, 0x1238 and 0x1010.
Induction gives concatenation with list append and length addition,
and the two required prefixes by forgetting the last exclusion.
From b onward use the suffix slice of W9, so the source exclusion is
automatic. For each abstract bind split evaluation and calls at the
same intermediate value. Thus a local SimRun on the slice can also
be used by the slice trace argument. For an ordinary piece use Steps
on that slice. No trace permutation or reordering of sibling subtrees
is permitted.

## Store invariant

For 2 ≤ j < 824 put C = capAt j, A = lists j, P(j,i) = A + 32i.
Tips start at 412. The live footprint of j is its 64-byte frame and
[A,A+72C). Records occupy the first 64C bytes, with logical capacity
C for lazy production and space for C more during reuse. Output
pointers begin at A+64C and STOP is this address plus 4C. The last
4C bytes are spare. The installer advances by exactly 72C. Hence
different footprints are disjoint by summing positive widths between
indices. For arithmetic use the single endpoint bound
0xc0000 + 72 Σ C < 0xfcf000 over these 822 indices. It can be proved
by grouping the constant rows in Uniform2752TopScan. All record bases
are 8-aligned, all stored pointers fit in 32 bits, and the frame pair
of siblings differs by xor 64 since the left index is even. The
root has frame only. Its LEFT is addr 2. Its list area has width zero.

Use Static at every frame, with END dynamic, and maintain the immutable
headers, parent, child, LIMIT, MOD, TRIPLE where applicable, OUT and
STOP. COMPLETE need not be initialized. At untouched outputs USED = OUT.
Maintain the saved control block at 0xb2000, x3 its address, x2 as above,
x6 = addr 1, x27 = 131, and the packet ports x5 = 0, x10 = 0x2000,
x11 = 64, x12 = 0x2040 at request boundaries. Packet word 8 stays
the tree identifier. x28 = addr 823 is required through the jump to
batch only. The combine loop reuses it. Preserve CallerFrame E throughout.
All writes after setup lie in the packet and reply [0x2000,0x2060),
the frames, or the list areas. For packed 32-bit stores prove preservation
of the other half of the aligned word, including LABEL beside TWIN,
TRIPLE beside COMPLETE, and OUT beside USED. Use an aligned-word
footprint for the filter, rounding its last pointer up to 8 bytes.

The setup follows from _ports and the installer loop invariant at index
j. The list cursor is 0xc0000 plus the preceding widths. At row selection
x13 is the leading power of two of j and x14 is 8 minus its log base
two when j is internal. The update doubles that power and decrements
the counter at powers of two. Thus the header fields are the joinQuery
fields. For tips the position is j−512 for j≥512, otherwise j−100.
These give the two consecutive ranges 0..311 and 312..411. TRIPLE
is 0x80000 plus 72 times that position. END = START, STEP = CUR = 0,
and x26 = x7 = 0 on entry to the walk.

Use Mem.Node with tipLR or joinLR. Strengthen it with the fact that
every stored join index is in range in the corresponding child list.
This extra fact is needed even for entries never used. A slot stores
the full value in two limbs, then the nonce and zero for a tip or
P(2j,li), P(2j+1,ri) for a join, then the parent label and a flag
for multiplicity greater than one in the current list. Tip abstract
Ent.li is zero, so decode the nonce by slot index. Old child addresses
remain valid as lists only extend and values and links never change.

For an insertion use the following local calculation, in every mode.
The tip packet uses the old length as nonce, loads the three triples'
node limbs at spacing 24 and packs their extra bits at 40,41,42.
The join packet uses the header, the tree word, both child limb pairs
in left-right order and two zero words. The entry values fit below
131·2^120, hence need no 129th bit. The reduction retains the low
120 bits of the response plus the third 64-bit word modulo 131 shifted
by 120. This is merkleNodeOf for these queries. The label uses only
the low 64 and next 56 bits, with weight ((2^64−1) mod M + 1) mod M
for M = modulus (j/2). This is 2^64 mod M. The product and addition
fit because the weight is at most 255 except at the root modulus
2^19 where it is zero. Thus comparing labels implements agree at
the parent. Use the existing hash and label block lemmas for the
packet and reduction. One query is appended, including on duplicates.

Twin scanning compares both full limbs. For each old value other than
the new one the multiplicity is unchanged. With zero older copies
the new flag stays zero. With one older copy the first equal slot and
the new slot are flagged. With two or more copies every old copy was
already flagged. This proves the new Node and the global sticky-bit
equation in mode zero. If D is the disjunction of duplicates outside
the current subtree, x26 ≠ 0 iff D or a duplicate inside the subtree.
On recursion into one child include the parent list and the other
child in D. On return regroup by associativity. Mode one and two
need only the per-slot flags.

## First pass, including the picked branch

Reuse the inside of Top2752ScanRoot.root_priced at the symbolic base
b on the suffix image. There is a specific point at which to strengthen
the statement. RootOut.picked gives Terminal but forgets the child
representations. Instead use root_kids, visit_priced twice and fill_run
as in the first lines of root_priced. Attach fillP_indices using
nextP_indices on both sides by SimRun.inv **before** mapping decide1.
At the root At.room is the left disjunct P = 1, despite zero
physical record capacity. The initial HalfIndexed follows by induction on the two empty shapes.
The extra fuel unit in fill_run is allowed by fillP_succ since room is
at most the sum of the two capacities. This also accounts for the final
attempt to descend to a full child when the abstract fuel would be zero.
The additional path invariant costs no steps.

Write (ok,y) for the fill result and u for its machine state. Keep
FillOut.left, right, twins, ctx, mem, regs and the two Indexed proofs.
For a miss, FillOut.miss says y.q = [] and the code is at full. The
failure of a child may have changed its descendants. Use the returned
y, never the state before the descent. For a hit, FillOut.hit gives

    y.q = v :: rest,   x17 = P(2,v.1),   x18 = P(3,v.2),
    v.1 < |y.l.es|,    v.2 < |y.r.es|,   x4 = x6 = addr 1.

Here the hardware root CUR already describes rest. The abstract
decision uses v :: rest. This one-head difference is harmless since
retry flattens the children alone. The matched branch to offer changes
only PC. The order in v is left then right even for an odd draw because
the right branch exchanges the roles of draw and partner.

On a hit with neither subtree twinned, x26 = 0 by FillOut.twins.
Thus decide1 is picked and the offer with x7 = 0 is terminal. By
pick_val and the two strict inequalities the abstract pair equals the
values of these two slots. In particular the successful root equation,
rewritten by evaluation of leaves, firstPass and pure, identifies that
pair with p. Width reduction gives the exact Terminal pair. Slot bounds
give Fits. Retain **both** proofs of InList using the two displayed
indices. The two Rep proofs and the Indexed proofs give Lists and
Records by the projection below, transported across the PC change.
This completes the picked case with no use of recovery.

On a hit with a twin, x26 = 1. The two offer branches reach batch.
On a miss the mode-zero full branch falls into batch regardless of
x26. Both have decide1 = retry y. TopBatch.restart sets x4 from
x28 and x7 to one, jumping to seek without a memory change. OutputStart
has survived for every frame by output_untouched and the frame 1
exception at offset 24. Use the preserved registers and memory directly,
since RetryAt.saved in the keygen specialization has the wrong link
for signing. In both outcomes the untouched-memory field of FillOut
suffices for CallerFrame and saved control. For the packet footprint
use the gap in CallerAddr. The actual call list through this split is
that of firstPass, since decide1, the root branches and restart are pure.

### Projection and flattening

For any subtree simultaneously represented and Indexed, structural
induction yields the Node and valid child indices for each of its
frames. To see that the two lists of frames partition 2..823, define
the descendants of j by repeated parent division, including j itself.
A strict descendant has a unique first child on the path up to j.
At a tip both children exceed 823. For shape fuel f use
j·2^f ≥ 412, preserved on descent and true at both roots. This rules
out a truncated join. Thus the recursive partition gives all frames
and the two siblings are disjoint. In the same induction on flatten
prove identity off the subtree and the stored NodeB on it by setH
at equal and unequal indices. For a join that NodeB has es,s,q from
the state and done = 0, use = []. For a tip s = 0, q = [] as well.
Consequently y gives precisely

    H₀ = flatten rootShapes.2 y.r
           (flatten rootShapes.1 y.l (fun _ => emptyNode)).

For either this heap or any later array of represented nodes, Lists
follows from Node.start and finish and the footprint bound. Given
InList at j with index i, substitute these equations in its room
inequality to get i < |es|. Equality of pointer naturals gives the
slot itself. Node.slots and joinLR give the two extracted child
pointers without truncation. Their index bounds and the children's
start and finish equations give InList in the corresponding child,
hence Records for every join. This argument does not require a
selected tree traversal or a uniqueness premise.

## Descending induction

At entry to batchDown T n H take 0 ≤ n ≤ 822. For n positive the PC
is seek, x4 = addr (n+1), x7 = 1. For n zero the PC is combine
(loc b 318) and x4 = x6 = addr 1. Keep the store invariant, the
child index property for every node, and these two predicates.

1. For 2 ≤ k ≤ n+1 the node is still H₀ k, with lazy Node of
   capacity C and OutputStart. At joins retain the original Cursor
   expressed on the **original** children, with STEP and CUR still
   in this frame. They may already have finished their own lists.
2. For n+1 < k < 824 use Kid with entries (H k).es, output (H k).use
   and record bound 2C. COMPLETE = A + 32·(H k).done. The complete
   prefix (H k).es.take (H k).done extends (H₀ k).es and
   done ≤ min C |es|. No relation to the current STEP or CUR is
   needed here. In particular batchNode keeps the old abstract s,q
   while the machine may have advanced both.

At n = 822 the second range is empty. At n = r+1 set j = r+2.
Its children, if any, are in the second range. The following single
node argument yields exactly the evaluated batchNode T j H, its calls,
and the next PC. All other frames retain their predicates by footprint
disjointness. For a parent pointing here, extension preserves every
old index. For all other old indices the endpoint lists are unchanged.
The postcondition is the invariant at r with setH at j. Induction and
the bind equation now give a path for batchDown with exactly its
evaluated heap and its calls. No recursion on machine fuel is needed.

### Completing a list

At a tip, seek either finds END = LIMIT or performs the insertion above
at nonce |es| and loops to seek. Induct on 5−|es| for tipsB. At full,
finish_list copies END to COMPLETE. The tip_out loop has, after i
iterations, stored P(j,0)..P(j,i−1) and has its next output at
OUT+4i. At the end set USED accordingly. This gives exactly range
|es| as the unfiltered indices.

At a join put L = H (2j), R = H (2j+1), X = take L.done L.es,
Y = take R.done R.es, D = |X|+|Y|. For moreB use its actual abstract
arguments es,s,q. Maintain Node with |es| ≤ C, the old entries as a
prefix, all indices in range, s ≤ D and one of the following states.

* Idle at seek, STEP = s, CUR = 0, q = [].
* Saved at seek, STEP = t, s = t+1. CUR is the partner base plus
  32c for c at most the clipped partner count. The draw exists.
  The list q is newP j X Y t filtered to partner indices ≥ c.

For the initial implication from Cursor, the two original child lengths
are ceil(s/2), floor(s/2). In the saved case the original draw at
floor(t/2) exists and the original partner length is exactly
floor(t/2)+t%2. Extension to X,Y leaves every inspected element unchanged
and cannot increase this clipped length. Thus the original filtered
queue is literally the required queue. Idle needs just s ≤ D.

At seek, |es| = C ends immediately even with a nonempty saved queue.
Otherwise process a saved cursor first. The scan tests successive
partners up to min(floor(t/2)+t%2, complete partner length), stopping
at the first equal label. This is the first element of q by the
definition of newP and the label equation. On match at index i the
stored cursor becomes i+1 in slot units. Strict order of the range
filter makes the new queue its tail. The matched insertion asks
askB with L.es and R.es, since the selected indices are inside their
complete prefixes. It returns to seek in mode one. With q empty the
remaining comparisons all fail, including the possibility of no tests.
Advance sets STEP = s and CUR = 0. This is a silent move to idle
with **no abstract fuel consumption**.

At idle, batch_draw computes D from the two COMPLETE−START distances.
Although the instruction order adds a complete address before
subtracting its start, the intermediate sum is below twice the memory
size. For s ≥ D the code reaches full. For s < D, have tests whether
the draw exists and clips the partner limit by COMPLETE. A missing
draw yields no pairs. Otherwise the same scan starts at c = 0. In
either case charge one abstract draw to set s' = s+1 and q' =
newP j X Y s. Use a temporary scan state with the partner cursor in
x16 instead of claiming that CUR has been stored. An empty scan
advances to idle, a hit consumes the additional ask and returns saved.

The fuel invariant is f ≥ C−|es| + D−s. It holds initially since
f = C+D. A draw or ask lowers the right side by one. When it is
zero the physical cap test already stops the loop. When f is positive
but s = D a saved queue can still be consumed. Never test D before
the saved queue. Factor the silent exhaustion as a local lemma before
the draw test, or prove idle first at fixed fuel and use it from saved.
This proves equality with moreB including its queries. Set F to the
result. END is now copied to COMPLETE, freezing exactly |F| records.

### Reuse and stable filtering

At combine for a nonroot join, mode becomes two. Let W be the list
of all pairs of indices from L.use and R.use in left-major order,
with multiplicities, before the label test. Its filter on agree is
exactly pairsB by filter over append and map. For left and right
positions a,b, the suffix to inspect is the rest of row a starting
at b followed by all later rows. x29 and x31 point to these positions,
x30 is the left end and the right end is reloaded from the sibling.
At left_out omit b until the right cursor has been initialized.
These pointers are into the children's output arrays, not their
record arrays. Kid.list supplies the loaded pointers and Kid.idx the
valid indices. Before the test the rolling right pointer advances
by four. After a mismatch use the next suffix, after row end advance
x29 by four and reset the right cursor. Empty rows require this last
transition even when the pair suffix is empty.

Induct on the number of remaining rows with a nested induction on
remaining positions in this row. A convenient equation for the
unexecuted abstract bind, with u indices already output and records B,
is

    useB j L.es R.es F
      (take (C−|u|) (filter agreePairs remainingW)) B u.

Maintain F as prefix of B, |B| ≤ |F|+|u|, the Node and index
properties, and the output representation of u up to USED. Initially
B = F and u is empty. No call is made on a mismatch. On equality,
search the half-open interval START..COMPLETE in increasing 32-byte
steps. Each test is precisely equality of both child indices, by
joinLR and injectivity of each child's affine slot map on valid
indices. The loop invariant at i is that the first i entries of F
failed. Thus success returns exactly findIdx? on F, even if several
indices would work. TWIN stores can change in this region, but L and
R fields cannot. In particular do not search the extension B beyond F.

On success x8 points at the old slot. On failure |u| < C gives
|B| < 2C, so matched may insert at END even when END ≥ LIMIT.
It issues askB, preserves x28..x31, and returns to use with x8
the old END and the new END one slot higher. These are precisely the
two branches of useB. Append the selected pointer at USED, increment
USED by four and compare with STOP. Equality is exactly |u'| = C
and makes the remaining take empty. Otherwise resume at the already
advanced right pointer. This proves the displayed equation by the
cons and nil rules for take and useB. On exhaustion or saturation the
records and the unfiltered output are the two projections of its
evaluation. The call list is the concatenation only of the misses
of the frozen lookup.

For both tip and join take the unfiltered index list U and the final
record list B. At filter iteration i the read pointer is OUT+4i,
the end is OUT+4|U|, and the write pointer is OUT+4k where k is the
length of the filter of take i U by multiplicity one in B. The first
k positions represent that filter. Positions from i onward still
represent drop i U. Since k ≤ i, loading before writing preserves this
suffix at i+1 even for k = i and for adjacent packed halves. The
Node twin equation makes the zero test exactly the loneB predicate,
using index validity to exclude count zero. At exit write the compacted
end to USED. This proves Kid, including size and index bounds, and
leaves COMPLETE unchanged. The final decrement by 64 moves x4 to
addr (j−1). At j = 2 it branches directly to combine, otherwise
it resets mode to one and jumps to seek. This is precisely the
control split in the descending induction.

## Return, trace and cost

For retry, evaluation of recover gives rootPick H at n = 0. Since
the evaluation of root is some p, case split on that option to
obtain some (a,c) with (a.val,c.val) = p. Apply the recovery suffix
of W9 with the two Kids at 2 and 3 and Static at 1. For picked use
the direct suffix proved above. Both suffixes are ordinary. In
particular x17,x18 and memory at the return still identify the two
selected slots, the link gives PC 0x1010 and x10 is one. The slot
values are below 2^128. Widening the two loaded pairs of limbs gives
chosenPair = p exactly. Apply HT3Walk.readable to Lists, Records
and the two InList proofs. This supplies the universal source bound,
including branches below an unselected slot if needed. The saved
stack, congruence of mark and CallerFrame.startup give the remaining
Chosen fields. CallerFrame also gives words 16 and 24, the boot span
and zero LOG by the loader. The root call equality follows by the
bind laws since the suffixes and both maps are pure. Use root_common
and calls_subset_footprint with footprint_of_qall for every query.

The constructed path from S stops at its first 0x1010. The independent
FixedSegment bound implies at most 609051 + 4408522852 = 4409131903
steps by W9's live-path comparison. This is below 4416094483.
Alternatively price the entire path directly at that latter bound.
Erase the exclusions to the two prefixes for either and package the
eight Returned fields. The four caller steps from E, the branch out
of 0x1010 and the following seed request belong to Returned.boot,
not this trace.

For transcription isolate three generic list proofs (filtered suffix,
frozen lookup, in-place filter), the two shape projections, and the
single-node preservation theorem before the induction on n. Use
Top2752ScanLoopB for the two cursor cases and the Top2752ScanUse
family for combination blocks. Keep the dependent existential for
the successful fill witnesses local to the picked continuation.
The traversal recurs on arbitrary fuel, row lengths and n, with no
unrolling at 822, 7183 or the machine allowance. Concrete arithmetic
is restricted to row endpoints, instruction windows and final sums.
This is a correspondence argument. It does not certify the independent
leaf simulation or the separate pricing arguments.
