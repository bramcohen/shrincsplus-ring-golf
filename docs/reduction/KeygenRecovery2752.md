# Keygen 2752 recovery induction

This is a proof plan for the retry field of [KeygenTie.Tie](../../src/Top2752KeygenTie.lean).
**From main** means provable from the named results and definitions on main.
**New** marks an invariant, bridge or strengthened statement still to prove.
Scan file names below omit the prefix `Top2752Scan`. Use the keygen image,
base b = 0x1148, and write PC k for `TopCombine.loc b k`.

For every T, x and w satisfying the strengthened retry postcondition below,
simulate [recover T x](../../src/Top2752Recovery.lean) with
`SimRun` from w. For every resulting z, o and cost require

    blocks ≤ 117080
    cycles ≤ 130 blocks + 4 mR,    mR = 6913925534
    TopCall.Terminal b z (o.map (KeygenTie.narrow ∘ scanFull.pair))
    TopCall.Saved z 0x1020.

Use the step allowances in [KeygenFuel2752](KeygenFuel2752.md) throughout.
The semantic proof must follow every hash answer in the simulation.

## Entry and the decreasing boundary

Write C(i) for the frame capacity, A(i) for the natural value of `lists i`,
D(i) for `outAt i`, and B(i) = 0x92000 + 64i. Use an immutable snapshot

    H₀ = flatten rootShapes.2 x.r (flatten rootShapes.1 x.l (fun _ => emptyNode)).

**New.** Relate machine u and current heap H at boundary p, 1 ≤ p ≤ 823,
by the following clauses.

* Keep `Saved` and `Env u T p` (Tips), in particular x6 = addr 1, ports,
  tree word zero, static fields and OUT through p, and the leaf triples.
  Require x4 = addr p. At p > 1 require PC 141 and x7 = 1. At p = 1
  require PC 318 and x7 = 2.
* At 2 ≤ i ≤ p keep H i = H₀ i, the [Rep](../../src/Top2752ScanRep.lean)
  `Node` for its entries with bound C(i), and OUT = USED = D(i) at
  offsets 48, 52 and STOP = D(i) + 4 C(i) at 56 for joins. Tips need
  only OUT. Use `tipLR` and bound 5 for i ≥ 412. At joins use `joinLR i`,
  `SmallLR` on the entries, and the formula of `Cursor` for s and q
  with the **snapshot** child entry lists. In particular their lengths
  are ⌊(s+1)/2⌋ and ⌊s/2⌋. The current child lists may already have grown.
* At p < i ≤ 823 let E, d, U be the es, done, use fields of H i. Require
  [Kid](../../src/Top2752ScanUseLay.lean) for E and U with bound 5 at tips,
  2 C(i) at joins. Require `compOf u i = A(i) + 32 d` and
  d ≤ min(C(i), |E|), with d = 5 at tips. The old entries (H₀ i).es
  are a prefix of E.take d. Thus U has length at most C(i), indexes E
  in bounds, and its packed pointers have the order of U. The slots
  and twin flags in `Kid.node` describe **all** of E.

**From main.** [First](../../src/Top2752ScanFirst.lean) gives `saved_out`.
In `Root.first_run`, unfold `RootOut` on retry. By `TipEnd.seek_pc` we
are at PC 141 in mode 1. The intermediate state v has `Ctx v T`, both
subtree representations and x28 preserved by `visitRegs`. The last
transition sets x4 to v.x28 and preserves memory. Apply `Ctx.env` at v
with OUT, then transport its fields. The mode-zero clause of `Ctx`
ends at v.

**New.** Strengthen `seekAt` with x28 = addr 823 and the initialized
headers above from `HT3FrameInstall2752` (`common` and the install
postcondition). Carry them to v by the `RootOut` footprint. Extend
`Sep.static_touch`'s disjointness argument to the aligned words at
48 and 56, which avoid the buffer, slots, frame base and offset 24.
Strengthen `Pass` on retry with the boundary at 823. Merely unpacking
the existential starting state in `First.passAt` does not supply these
initial facts.

**Proved.** [passAt.descending](../../src/Top2752ScanFlatten.lean)
projects the two recursive `Rep` proofs onto H₀ by induction on shape. At each join `setH` fixes the parent and `flatten_outside`
protects it and the opposite subtree. Use `Blocks.root_nodes`,
`nodes_nodup` and `nodes_lt` for separation and bounds. For coverage,
each k in 2..823 has a unique chain by floor division by two back to
2 or 3. Each proper ancestor is below 412 and there are at most eight
edges. Thus `shape 9` follows every such chain and stops at exactly
the tips. This gives all pending nodes with done = 0 and use empty.

**New.** Supply `SmallLR` independently. A word holding an encoded
pointer alone cannot bound its natural index. Prove a
[PathInv](../../src/Alias29Sim.lean) of `firstPass` saying that at every
join both the entries' index pairs and all queued pairs index the two
current child lists. Induct on shape for `nextP` and on fuel for `fillP`
with the extra conclusion that entry lists only extend. Empty states
satisfy it. On a child call, transport old bounds along prefixes even
when a failed call advanced descendants. For `newP` the successful
indexed read bounds one coordinate and membership in the clipped
range bounds the other. Filtering or popping preserves these bounds,
and `askP` copies the pair for every answer. Root dispatch selects
subtrees with the same property. Apply `SimRun.inv`, then the child
`Node.bound` and capacity bounds to get both coordinates below 2³².
A fixed-oracle validity result alone would miss branches that answer
a repeated query differently.

## Frame preservation

**From main.** `UseLay.out_eq` gives D = A + 64 C. Use `out_facts`,
`wideL`, `frame_nat`, `LoopW.own_not_writes_w`, `node_congr`,
`Kid.keep`, `output_keep` and `Env.keep` for individual transports.

**In Lean.** [TurnKeep](../../src/Top2752ScanJoinTurn.lean) composes
the footprints of seek (`LoopOutW.turnKeep`), COMPLETE (`TurnKeep.load`),
the combine branches (`same`, `put2`, `of_away`, `of_grid`) and filtering
(`filtered`) with `TurnKeep.trans`. It preserves x3 and the port
registers. `TurnAway` extends the write allowance in `UseTurn.Away`
by the word at B(P)+24. The allowance covers scratch, the frame base,
2 C(P) slots, the words at offsets 40 and 48 and the packed array
[D,D+4C). `TurnKeep.env` takes the tree word separately because it
lies in scratch. `TurnKeep.saved` preserves the link at 0xb2000,
between the frames and the lists. `LoopOutW.output` keeps OUT, USED
and STOP through seek on the active frame.

[FinishedGap](../../src/Top2752ScanFinishedGap.lean) proves
D(i)+8 C(i) = A(i+1) and the inequality for all later lists.
`TurnKeep.read` uses the full aligned eight-byte interval, including
the partly used word when C = 5. For i ≠ P the footprint preserves
the frame, `Node`, `Cursor`, `compOf` and `Kid` on either side of P.
The join loop still has to compose the phase results along its run.

## One node

### Tips, 823 down to 412

**From main.** [tip_batch](../../src/Top2752ScanTipBatch.lean) simulates
the tip branch in 645 steps. `tips_loop` extends to five, and
`tip_end`, `survivors_lone` and `lone_iff` give the filtered pointers,
USED and transfer to P−1. Range membership gives the index and size
bounds after filtering.

**Proved.** [tip_batch_counted](../../src/Top2752ScanTipBatch.lean)
keeps `TipDone`, `Fair`, COMPLETE = A + 160 and OUT = D. It charges
exactly 5 − |es| compression blocks for a tip with |es| old entries.
[tips_loop_counted](../../src/Top2752ScanTips.lean) counts one block
per remaining draw. [tip_end_layout](../../src/Top2752ScanTipEnd.lean)
uses `FinishedTip.words` at B+48 to retain OUT while USED changes in
the other half of the word. Finishing the list adds no blocks.

**New.** Combine these fields with the input-prefix invariant and the
filtered pointers to establish `Kid` and the completion clauses at P,
transporting the other nodes as above.

### Joins, 411 down to 2

Let c = C(P). Write le, re for the full child lists, Lu, Ru for
their usable indices, m = |Lu| and n = |Ru|. Split le = X ++ tX
and re = Y ++ tY at the respective done counts. Put these in `Ch`
with the child bounds and slot relations.

**From main.** The boundary gives every field of
[HeldW](../../src/Top2752ScanLoopW.lean) by take/drop recombination.
The complete lengths are at most the child capacities even when
the full lengths need twice those capacities.

**Proved.** [Cursor.to_batch and Descending.join](../../src/Top2752ScanFlatten.lean)
convert `Cursor` to `MoreB.CursorB`. With zero cursor take
the first disjunct unchanged. Otherwise s = t+1. At t = 2a the old
lengths are (a+1,a), so `newP` reads X[a] and tests exactly the first
a entries of Y. At t = 2a+1 they are (a+1,a+1), and it reads Y[a]
against the first a+1 entries of X. Prefix preservation fixes all
these reads and the clipped range in either case. The same filter
therefore gives q. The cursor index k ≤ partners t is bounded by the
opposite complete length, and t < |X|+|Y|.

**Proved.** [complete_w_bound](../../src/Top2752ScanLoopEntry.lean)
uses f = c+|X|+|Y|, so `mu P K es s ≤ f`. From `HeldW`, the batch cursor
and the draw bound, it reaches PC 300 within the completion allowance
in [KeygenFuel2752](KeygenFuel2752.md#retry), using at most c blocks.

* Full uses `moreB_full` and `full_exit_w` regardless of cursor.
* With room and zero cursor use `claim0w_all`.
* With room and a live cursor use `seek_join`, `live_have_b`, then
  `claimHw_all` at machine step t and model step t+1, including when
  the filtered queue is empty. Transport `HeldW` over the read-only
  prologue and compose the footprint by `LoopOutW.pre`.

All three end at PC 300 with `LoopOutW`. Freeze the resulting list F,
r = |F| ≤ c.

**Proved.** [batchNode_completed](../../src/Top2752ScanDescend.lean)
uses prefix extension through `tipsB`, `moreB` and `useB` on every
oracle branch. The initial list survives within the first `done` entries
even when `useB` appends more. `Descending.advance` needs the pending
memory words preserved. `Descending.tip_batch` discharges this condition
at a tip and moves the boundary down one frame.

**New.** Induct on `moreB` fuel for `SmallLR F`.
The live queue is bounded by X,Y by the same indexed-read and range
argument, and every newly drawn queue satisfies these bounds.
`askB` appends exactly these indices. The full, exhausted and zero-fuel
cases return the current list.

**Proved.** [claim0w_all and claimHw_all](../../src/Top2752ScanLoopW.lean)
keep the exact block count through the wide loop. The number of
blocks plus the initial list length equals |F|. Each appended answer
costs one block. A full or exhausted loop exits without adding any.


### Combining the usable pairs

**Lean.** [CombineStart.initial](../../src/Top2752ScanUseInitial.lean)
constructs [Next.Initial](../../src/TopBatchNextFull.lean) for
`gP P r m n` at PC 300. Its inputs are the lazy loop's frame, mode,
environment and node, both child `Kid`s, and the parent's initial
USED and STOP. The COMPLETE write copies END to B+44, keeping the
low half at B+40. The resulting `Head`, the parent node widened to
two capacities and the preserved child outputs give the layout data.

[CombineStart.load and CombineStart.enter](../../src/Top2752ScanUseEnter.lean)
also take `SmallLR F`. After nine steps at PC 322, `CombAt` holds
for F and empty output with x29 at the left start. If m = 0 the
tenth step goes to PC 351 and `pairsB` is empty. Otherwise the first
right cursor is ready at PC 324 after eleven steps, and `pairsB`
equals `pairsFrom` at (0,0). Both exits retain the exact memory
update and register frame.

**New.** At PC 324 retain `CombAt` for current entries E and output
indices O. In particular F is a prefix of E, `SmallLR E` holds, and
O consists of valid indices with packed output and USED = D+4|O|.
Keep |E| ≤ r+|O|, |O| < c, i < m, j ≤ n and x29, x31 at the left
and right starts plus 4i, 4j respectively. Apply `CombAt.cursor` to
the current `itemsOf`. The exact remaining program is

    useB P le re F ((pairsFrom P le re Lu Ru i j).take (c - |O|)) E O.

By [pairs_start](../../src/Top2752ScanUseModel.lean) this starts at
the required capped `pairsB`. Induct on (m−1−i)(n+1)+(n+1−j).
Each comparison or row change subtracts one. In a hit case taking
a positive number from a cons keeps its head and reduces the tail
allowance by one. The following local steps are **from main**.

1. At j = n, `Next.end_row` and `pairs_row` move to (i+1,0), or
   `pairs_last` gives the empty remainder and PC 351. This handles
   n = 0 without a pointer dereference.
2. At j < n, `label_iff` identifies the comparison with `agree`.
   On a miss `Next.compare_one` and `pairs_miss` give (i,j+1)
   with unchanged lists. Use `CombAt.keep` on read-only steps.
3. On a hit `pairs_hit` gives the head (Lu[i],Ru[j]).
   [hit_step](../../src/Top2752ScanUseTurn.lean) supplies an
   intermediate `Next.Query` with the same memory, x8 = A,
   x9 = A+32r and x17,x18 the child pointers by `kid_row`.
   For every k < r use `agrees_iff` there and F[k] = E[k].
   The queried indices are small by the child bounds. Thus
   `Skipped` through k and agreement at k give `findIdx_some`
   at k, and `Skipped` through r gives `findIdx_none`. The search
   is restricted to F even after earlier fresh insertions.
4. On reuse `useB_reuse` and `CombAt.put2` append k to O and leave
   E fixed. On absence the machine is at PC 240 with the right
   cursor already incremented. Since |E| ≤ r+|O| < 2c,
   `useB_new` and `fresh_turn` append the answer of the same
   `askB` to E and its old length to O. Both branches preserve
   |E| ≤ r+|O| and either resume at (i,j+1) or reach PC 351
   with |O| = c and an empty remaining take.

**New.** Rebuild `itemsOf` from the current memory after each hit.
An insertion can change a twin flag on a record already referenced
by O. Carry the footprint through both puts and through `fresh_turn`.
Strengthen its cost postcondition to retain the one block of the
pair step. Charge the remaining hit budget against c−|O|, independently
of the comparison count. At PC 351 apply `useB_nil` and `CombAt.ready`.

### Filtering and induction

**From main.** For the final E,O, `survivors_of` identifies survivors
of the current items with `(loneB E O).map (ptrP P)`. This counts
occurrences in E including the fresh suffix. [Next.finish](../../src/TopBatchNextRun.lean)
gives `Filtered`, including USED, the compacted output, register
preservation and the two memory preservation laws.

**In Lean.** [CombAt.finish](../../src/Top2752ScanJoinTurn.lean) runs
the filter from PC 351 in at most 8 C(P)+10 steps. `CombAt.filtered`
keeps the slots through `Filtered.mem` and uses `Head.filtered` to read
the 32-bit COMPLETE and OUT fields through `Filtered.words`. OUT survives
even though USED changes in the same 64-bit word. The result includes
`Env` through P−1 and a `FinishedFrame` with entries E, done = |F| and
use = loneB E O. The program places addr (P−1) in x4. For P = 2 it
keeps mode 2 and goes to PC 318. For P > 2 it sets mode 1 and goes
to PC 141.

Given the footprint of the full turn, `TurnKeep.advance` carries the
finished frames to the heap obtained by this single `setH` update.

**New.** Combine this step with the `batchNode` join equation and the
old-prefix relation F = E.take r to assemble the boundary at P−1.

**New.** For `batchDown T n H` start at p = n+1. At zero take the
pure result at boundary 1. At n+1 simulate node n+2 by the appropriate
turn above, bind its result H' at boundary n+1 to the induction
hypothesis, and add costs. This gives boundary 1 from the snapshot
at n = 822. Use `Fair.add` with separate block inequalities. In
particular `Fair` alone only bounds blocks by steps. Retain the exact
single-query charges of `tip_any` and `pair_wide` before weakening
the simulations to `Fair`, then sum one per append, at most 5 per tip and c+c per
join. The fixed-oracle `Blocks.batchNode_blocks` checks the same
account independently.

## Root search and return

**New.** Instantiate [TopBatch.Children](../../src/TopBatchSearch2752.lean)
at boundary 1 with lengths m,n of U₂,U₃. The root frame spans 64
bytes. Its static left field makes `prepared` set x28 to addr 2,
spanning both child frames, and x29,x30 to D(2), D(2)+4m.
The reads at x28+112,+116 give D(3), D(3)+4n. Memory is unchanged.
For each [Range](../../src/TopCombineWalk.lean) use `out_facts` and
`Kid.size` for the span and endpoint. At each position i, `kid_row`
identifies the pointer with A(k)+32 Uₖ[i] and proves the 32-byte
record fits, for k = 2,3. No position is needed in an empty range.

**New.** For in-range i,j, unfold `Match` on these pointers.
Read the low half at slot offset 24 by the calculation of
`label_word`. Apply `Slot.label` with 2/2 = 3/2 = 1 and
`ofNat_half_inj` to obtain equivalence with

    agree 1 (atE (H 2).es U₂[i]) (atE (H 3).es U₃[j]) = true.

The nonroot `label_iff` has a 2 ≤ P hypothesis. Use its field
calculation directly here. By `pairsB_rows`, each row preserves
the right order under filtering and mapping, and concatenation
preserves the left order. Thus `NoRows` is equivalent to an empty
pair list. For `First i j`, all earlier rows are empty and all
earlier columns in row i fail, so the head is (U₂[i],U₃[j]).
Conversely a nonempty head comes from the least nonempty row and
its least passing column, giving `First` and that head. This is an
existential statement about positions, valid even for repeated indices.

**From main.** `combine_root` returns either `NoRows` at miss or a
`Pair` containing `First` at offer, with mode 2 and `Kept`.
`pickH_val` identifies the values of both selected trees.

**New.** On miss, `rootPick` is none and PC 376 is b+0x5e0.
On offer, `Pair.left` and `Pair.right` put the two selected pointers
in x17 and x18. Transport the slots by `Kept.mem`, apply `node_slot`
and `pickH_val`, and unfold `scanFull.pair` and `narrow` to get the
mapped `rootPick` pair. The starts are eight-byte aligned by
`out_facts`, hence so are these pointers. Apply `fits_of_bounds`
using the record bounds. PC 368 is b+0x5c0 and mode 2 rules out
retry. Both paths keep `Saved` by `Kept`. Bind this deterministic
search to the heap simulation and return the pure `rootPick`.
It adds at most (8n+6)m+6 steps and zero blocks. The summed step
bound and `Fair` now give the stated cycle inequality.
