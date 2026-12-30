# Carrying the HT3 write path to the root

This is a paper strengthening of the execution proof. The main tree at
a2e88c8eb contains the initial SignLogHT3Walk heap and store modules and
HT3FinalRoot2752. For the execution inductions use SignLogHT3WalkBudget2752
and its dependencies at baccc8669. For the consumer use
SignLogTraversalBanks2752 at 7486f90443. These are source references for
integration, not a claim that the three trees have built together.

## Interface

In Alias29.U2752.SignerLog.HT3Walk with the opens of WalkBudget, retain
the following prefix theorem as an intermediate export.

```lean
variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}
theorem walk_from_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    FixedSegment im hash (fun t => WalkEnd b r M ra t ∧ WalkWrites r t) r 99730 975912094

def AtScanOrReturned (rb ra : Word) (r t : MachineState) : Prop :=
  WalkWrites r t ∧
    ((∃ m n : Nat, m ≤ 7183 ∧ n ≤ 7183 ∧ HT3.Last.Ready t rb ra m n) ∨
      ∃ v, TopCall.Returned v t ra 1 (TopCall.pair v))
```

The main export `walk_to_scan_writes` has exactly the binders of
`walk_from_writes` and conclusion

```lean
FixedSegment im hash (AtScanOrReturned rb ra r) r 132938 3674825977
```

The early return branch can additionally retain `WalkWrites r v` inside
the existential, by saving the path before acceptance. At the root scan
the selected and failed continuations both start with the actual scan
state. The signer instantiation takes rb = 0x5808 and ra = 0x1010.
The loaded input supplies the bank base for `WalkWrites.fromSeek`.
This interface leaves root choice, source readability and copying to
the respective consumers.

An arbitrary `Steps` proof cannot identify these events. In particular
the instruction sequence does not supply a layout or a strict room proof.
Also `FixedSegment.closed` can discharge any postcondition on a closed
branch. We strengthen the postcondition of the actual construction,
without extracting a reached state from an arbitrary segment.

## Local extension

Use an auxiliary relation

```lean
def ExtendsWrites (s t : MachineState) : Prop :=
  ∀ a : MachineState, WalkWrites a s → WalkWrites a t
```

Identity returns its argument. Compose two extensions by function
composition at each a. For each event lemma producing an existential
endpoint t from s, keep all the existing conjuncts and add
`ExtendsWrites s t` under that same existential. For a segment with
post `Eq t`, bind by substituting the endpoint equality. The two paths
then meet at precisely t. A change of reference heap q in a snapshot
never changes a. In continuation proofs carry `WalkWrites a s` and pass
the extended proof to the continuation. These transformations leave all
block, cycle and termination arguments unchanged.

The following rule handles every lazy insertion. At the input s of the
Store take its actual pointer `s.getReg .x4 = frame j`, its actual
`n = c j` and the local proof of `2 ≤ j`, `j < 824` and `c j < cap j`.
Given heap H based at q the missing count equality is

```lean
(H.finish j lo hi).trans
  (congrArg (fun z : Nat => z + 32 * c j) (H.start j (by omega) hi).symm)
```

For HeapUpTo use `H.finish j lo le_rfl hi` at its frontier j.
Apply `WalkWrites.put` to the incoming path, these facts and the
very Store used to prove the heap update. A weak bound alone would
allow a tip with n = cap j = 5. In the nonfull branch the bound and
disequality yield strict room. This is unrelated to whether a hash
produces a surviving item.

* In `Inv.tip` and `tip_insert_one` use the existing
  `Store s t u v (c k) (TopSeek.loc b 65 + 308)`. The read-only
  prelude is already inside Store. Carry the latter extension out of
  `Snap.insert`.
* In `match_insert` and `match_one` the incoming state u is at the
  match. Apply `WalkWrites.write` to `at43.ptr` and the Write w from
  `TopSeek.matched`. Now use **t**, the post-cursor state, with ptrT,
  the updated heap ht, and `Store t t u1 v ...`. Here ht is obtained by
  after_cursor and truncation. The count is unchanged by that update.
  Use Heap in the first pass and HeapUpTo in the second. Both indices
  are between 2 and 411. The room argument of each lemma is exactly
  the one needed.
* For `Inv.advance` and `JAt.advance`, take `read` up to the input of
  `TopSeek.advance` via the incoming Kept.mem, then `write` with x4
  there and w. No put occurs. The write rule also allows frame 1.

## First pass and switch

In `Inv.run_cont` fix a, append `WalkWrites a s` after Inv in the
induction, and change cont to

```lean
∀ t e bb, ExitR b r M t e bb → WalkWrites a t →
  FixedSegment im hash post t (B + bb) (K + e)
```

Keep the same induction on the upper bound of mu. Both descents use
the local mem in `Inv.descend`. The full exit uses keep.mem from
seek_full_data. A tip uses its put. The live and resumed row branches
compose the Kept witnesses for dispatch and scan up to the match or
advance. In the exhaustion lemmas use the advance extension once,
including its Kept prefix. In the match lemmas precede match_insert by
the combined read. In the root match exit pass the combined read
`(keep0.trans keep).mem` to cont. The path at this exit ends at loc 43.

In walk_all, full transfer uses the memory equality returned by
TopBatch.full in start_of_full. For the root offer use the Write at
frame 1 inside Exit.root_offer, followed by its local vm for setPC.
A selected offer gives the early disjunct by Returned.mem. Restart
uses setPC memory equality and TopBatch.restart memory equality in
start_of_restart. Thus start_end receives a path in either entry case.
The full and restart paths begin at their actual transfer inputs,
even when the control proof also refers back to an earlier Inv.

## Tips and joins

Add the current path to both inductions of Snap.tips and to its
continuation at frame 411. At a tip with positive deficit use Snap.insert
as above and recurse on the smaller deficit. At zero deficit the heap
bound gives fullness. Inside finish_full_tip extend by keep.mem from
seek_full_any, then use `WalkWrites.tip` with tip and fin at the
post-seek state. Rewrite both witnesses using
`(frame k).toNat = node k` by frame_nat and the definition of node.
Export the extension through Snap.finish and recurse on the smaller
frame. Snap.of_start and the conversion to JAt at 411 change only
logical data.

Add the extension to the endpoint tuple of LazyOut. Its cons composes
the first extension with the recursive one. Its stop takes a read
witness, from Kept in JAt.full or `keepA.trans row.toKept` in the
done branch of JAt.fresh. In JAt.range both exhaustion cases use
JAt.advance with the combined Kept. The hit case uses the same combined
read then match_one. This treats fresh and live cursors uniformly in
the existing strong induction on jPot.

In JAt.combine, unpack JAt.input as in JoinFrame. Retain inp and the
Loop.Batch witness bt returned alongside the segment by
HT3.FixedBatch.batch. Apply `WalkWrites.batch` with j = f, h.lo,
the upper bound from h.hi and `gf.trans (frame_nat ...)` after
unfolding node. Use **the same** g, p, m, image, code base, items and
cost as inp and bt. No reconstruction from the output length and no
short constructor are needed. Compose lazy and combine in JAt.frame.
The 406 successor cases of JAt.down process 411 through 6. The base
case contributes only JAt.lazy at 5. This gives the extension in
Snap.toFive and hence the strengthened walk_all. Start with
`WalkWrites.start` in walk_from and repeat its budget weakening.

## Direct continuation from Five

Unpack Five at its actual endpoint. The pc is already loc 159.
Use JAt.combine at 5, JAt.frame at 4 and 3, then JAt.lazy at 2.
All three decrements satisfy the premise f ≥ 3. At 2 take JAt.input
and HT3.FixedBatch.batch directly as in JAt.combine, including the
batch extension, with no call to JAt.after at 2. The parent address
reduces to 0x92040. The following facts construct HT3.Last.Context
for HT3.Last.ready in HT3FinalRoot2752, writing h for the JAt at
the input of this last batch.

* gf fixes g.f = 0x92080. ga and h.above give the heap floor.
  h.x6 gives the root. For TopCall.Saved use h.regs at x3 and ctrl,
  then h.heap.outside at h.free, h.link and link.
* Read 0x92050 as frame 1 offset 16 by read_frame and word_lo.
  Apply h.heap.static at 1 and h.shape.left at 1. The result is
  frame 2, giving the required natural address.
* Unpack `(h.mem.done 3 ...).out` once, as in child_facts. Set
  d = outStart q 3 and n to the returned length. This supplies used
  and n ≤ cap 3. Take out from h.mem.outW at 3. By gd, gc
  and h.apart at 2 and 3, g.d + 4*g.cap is at most
  listStart q 2 + 72*cap 2 ≤ listStart q 3 ≤ d.
* For Last.ListData use h.shape.listAlign at 3 and h.top at 3
  with n ≤ cap 3. For each slot take the same witness as in
  child_facts from `(h.mem.done 3 ...).out` and Output.get.
  The read is listStart q 3 + 32*i' with i' < 2 * cap 3. Alignment
  and the bound for another 32 bytes follow from those same two
  facts. This proves the natural number slot conditions directly.

Last.ready now supplies the root pc, registers, saved link, lists
and alignment. The left length is at most cap 2 by survivors_le,
bt.size and gc. This proves the scan disjunct and carries the path
through the last physical write. For a subsequent hit or miss use
the respective root return mem field with read. For Copied or Saved
apply the bank consumer at the scan input before the copy.

## Budget check

For a fresh upper bound independent of the cursor use
`jPot ≤ recSum C + stepSum X + 220*X` with C = cap f and
X = 2*cap (2*f)+1. If st f < X use joinCost_le and the definition
of stepLeft. If st f = X, curOk excludes a nonzero cursor and the
join charge vanishes. stepOk excludes larger values. The lazy price
adds 25. For K = cap (2*f), stepSum (2*K+1) = 4*K*K + 44*(2*K+1).
The combine price is exactly JoinFrame.combinePrice.

| frame | lazy including 25 | combine | blocks at most |
|---|---:|---:|---:|
| 5 | already paid | 49,229,861 | 1,492 |
| 4 | 9,901,411 | 49,229,861 | 2,984 |
| 3 | 193,375,997 | 1,101,900,378 | 14,366 |
| 2 | 193,375,997 | 1,101,900,378 | 14,366 |

For 2, LazyOut gives B + c 2 ≤ c' 2 ≤ cap 2 and bt.blocks
gives the other cap 2. The ordinary bound drops the nonnegative
final potential. Thus the suffix costs at most 33,208 blocks and
2,698,913,883 ordinary cycles. Bind it to the prefix, using next
and weakening for the early branch. This gives the stated totals
and leaves 643,696,875 ordinary cycles under the 4,318,522,852
walk allowance in launch_bind, before the scan and its continuation.

## Installed-input specialization

For the fixed-batch construction take SignLogHT3FixedBatch2752 at
446beba66 (same file at f1e31ea26). Its Reports at hash h supplies
t, xs, c, o, the Loop.Batch, and FixedSegment ending at that t with
c.blocks and o, where c.cycles = o + 130*c.blocks. This is the
batch supplier used above.

The entry corollary `walk_loaded_writes` keeps the six code arguments
seek, tips, twins, batch, comb and ret of walk_from_writes, fixing
b = 0x5a3c and rb = 0x5808. For any seed, ra, sp, r and hash h its
remaining implication is

```lean
HT3.Launch.Loaded .sign h seed ra sp r →
  FixedSegment im h (AtScanOrReturned 0x5808 ra r) r 132938 3674825977
```

In particular no extra assumption of empty output arrays is needed.
Write a for the loaded witness. The three code equalities reduce to
equalities at 0x5cb8, 0x5dc8 and 0x5cbc, respectively. Use a.pc,
a.last, a.link, a.initial.1.control.link.ctrl and Layout.walkRegisters
for the register and link premises. In HT3.Launch.Layout take walkShape,
walkHeap, initialCount and initialStep. The initial functions give hc
and hst by reduction.

For j from 2 through 823 use walkStart and walkCapacity to rewrite
listStart and cap to start and capacity. The allocation lemma gives
the floor 0xc0000 and top bound 0x4d7210, hence the required 24-bit
bound. For j < k, apply Layout.mono at j+1 ≤ k and expand start (j+1)
to obtain the full 72-byte separation. In Written, 0xb2000 is above
the ports and both possible frame words by frame_nat and frame_add_nat,
and strictly below every list by the floor. Thus free holds.

For Outs.out and Outs.stop use Heap.pool with walkHeap and a at
the very first seek. Convert node j back to (frame j).toNat and
use 68 = 64 + 4. For Outs.used one must read the **upper** half
of the same dword as out. Unpack a.trace and record.snapshot.init
as in Heap.pool. At frame j offset 48 the aligned dword differs
from addr 512 and addr 256 + 24 by reduction modulo 64. Its address
is within the installed frames even for j = 823. Apply par.keep
and the snapshot memory equality there. In readAt at offset 52
the aligned offset is 48, so this transports the high half, too.
Apply TopSeek.word_eq_getWord32, the readback field used in
HT3FrameRead2752 (equal to the truncated output pointer), outputWord
and roundtrip using allocation. This gives start j + 64*capacity j,
as required. Pool alone would leave this high half unconstrained.
