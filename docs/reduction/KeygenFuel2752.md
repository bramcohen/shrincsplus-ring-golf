# Fuel for the two keygen passes at 2,752 bytes

**Conditional paper bound.** The [keygen tie](../../src/Top2752KeygenTie.lean)
fits with a budget of **35,927,244,261 cycles**, leaving **32,792,232,475**
under 2³⁶. This is a uniform worst-case allowance for the path proof.
The expected compression cost is a separate field. The calculation
requires the image simulations with the invariants below, including
the leaf simulation against the same oracle program and the recovery
loop. It does not establish those simulations.

Write C(j) for [cap](../../src/Uniform2752TopScan.lean#L17-L30) at
j = 2,…,823. At a join write L = C(2j), R = C(2j+1), X = L+R.
Use c = C(j) only for nonroot nodes. Tips 412,…,823 have c = 5.
All sums below use these constants, independent of the answers or key.

## Spend the actual prefix in a bind

The old recurrence reserved a whole child traversal on every draw.
At the root that gave a step allowance
of 60,979,695,945,695,117,797,292,835. A bound on the realized steps
in its postcondition alone does not let `SimRun.conseq` reduce the
required starting fuel.

[SimRun.bind_remaining](../../src/Top2752ScanBind.lean#L11) is a variant
of [SimRun0.bind](../../src/Alias29Sim.lean#L256-L280).
Given a total M, run the first part at m ≤ M. For every output satisfying
its postcondition with actual cost a and a.steps ≤ m, allow the continuation
to use a bound n depending on that output and a, with a.steps + n ≤ M.
The composition needs M. Indeed start the first part at any fuel ≥ M.
Its continuation receives fuel − a.steps ≥ n. The second post gives
b.steps ≤ n, hence (a.add b).steps ≤ M. The same `Nat.sub_sub` and
`charge_charge` equalities as in bind prove the result. Keep the
`Out` conjunct as in `SimRun.bind`. The theorem also works with
n = M − a.steps and weakening a smaller continuation bound upwards.

In each segment carry [Fair](../../src/Top2752ScanVisit.lean#L109),
in particular cycles ≤ 4 steps + 130 blocks, and a separate block
counter. Both inequalities add. Carry the counter **before** weakening
the local HASH postconditions to Fair. Each tip or join insertion below
uses one one-block call, including repeated queries. All other steps in
the two passes use zero. See [tip_step](../../src/Top2752ScanTip.lean#L81-L93),
[pair_step](../../src/Top2752ScanPair.lean) and
[pair_wide](../../src/Top2752ScanPairWide.lean). The model counts in
[ScanBlocks](../../src/Top2752ScanBlocks.lean) are checks on this
accounting. Bounds for a fixed answer function alone do not establish
a postcondition for every branch of a simulation.

## First pass

[First-pass execution](../../src/Top2752ScanRoot.lean#L321) now proves the
step and block bounds for every branch starting at the root seek. The
[concrete keygen field](../../src/Top2752ScanFirst.lean#L69) carries them
through to the picked or retry state. The whole-image estimate still
depends on the other phases.

A successful visit adds one entry at the visited node
([nextP_grows](../../src/Top2752ScanFuel.lean#L46-L49)).
A failed child ends the entire fill immediately and that failure passes
out through each pending visit. No subsequent first-pass draw needs the
unused credit of a failed subtree.

For a represented state at a nonroot node let r = c − length(es).
Associate a step allowance V and a block allowance Q with the subtree.

* At a tip use V = 111(r+1), Q = r.
* At a join let U = 40+4X, J = 51+7c and
  d = (L − length(left.es)) + (R − length(right.es)).
  Write I = V(left)+V(right)+(d+1)U. Use
  V = I + r(U+J), Q = Q(left)+Q(right)+r.

[The visit proof](../../src/Top2752ScanNext.lean) runs at V by structural
induction on the shape.
On success require steps + V(new) ≤ V(old) and blocks + Q(new) ≤ Q(old).
On failure require just steps ≤ V(old) and blocks ≤ Q(old).
These inequalities refer to the entire visited subtree. The sibling
allowance is untouched.

A full nonroot node needs four steps by `seek_full`, covered even at
r = 0. A nonfull tip costs at most 6+62+7·5+8 = 111. For a nonfull
join use the following fill lemma. The allowance I is for entry with
zero cursor. General entry uses I+U. On success the remaining credit
must cover I at the returned half, with no claim that its cursor is
zero. In either case take Q(left)+Q(right) as the fill block allowance,
retaining the updated sum on success.

1. For a live cursor, [live_step](../../src/Top2752ScanVisit.lean#L202-L209)
   costs at most 30+4X. It returns a hit or advances to zero cursor
   without changing either child. Spend the extra U once. No recursion
   through the same live cursor is needed.
2. At zero cursor, `seek_at` and `join_draw` together use at most
   6+12 = 18 steps. Call the indicated child with its own V, which
   fits after these steps since I includes at least one U.
   On failure terminate. On success the immediate child list grew by
   one, so d falls by one. Resume at cost 6 and scan partners at cost
   at most 15+4X by [partner_step](../../src/Top2752ScanPartner.lean#L240-L253).
   Indeed the half-step is the old sum of the child lengths by
   [Cursor](../../src/Top2752ScanRep.lean#L95-L101), and the number of
   remaining partners is at most X. The total outside the child is
   ≤ 39+4X ≤ U. Thus if the child used a steps, the new I satisfies
   18+a+6+15+4X+I(new) ≤ I(old). Stop on a hit or recurse at zero
   cursor with I(new). The block inequality follows from the child's
   postcondition. [The fill loop](../../src/Top2752ScanFill.lean#L206)
   inducts on the model fuel f under d ≤ f. The final failed draw is
   covered by the +1. The [join](../../src/Top2752ScanNext.lean#L217)
   uses `fillP_succ` at the model fuel boundary. At d = 0 a requested
   child must already be full.
3. After a successful fill, `pair_step` costs at most J and appends one
   entry at the join. The one unit of r spent here pays U for general
   entry, J for insertion and one block. This restores V and Q for
   the next visit. On a failed fill no pair call is made.

At the root use general entry with initially empty children and add
six steps for the decision, including the transition into retry
([root_priced](../../src/Top2752ScanRoot.lean#L224)). There is no
root insertion. This gives

    mP = 412·111·6 + Σ(j=2..411) [(X+c+2)U + cJ] + (X₁+2)U₁ + 6
       = 274,392 + 1,201,504,852 + 826,217,478 = 2,027,996,722
    BP = Σ(j=2..823) C(j) = 59,570,    XP = 4 mP.

This sum leaves one spare U per nonroot join. In the
[Lean recurrence](../../src/Top2752ScanFuelPrice.lean), the idle allowance I includes
U and each available parent slot pays U + J. Thus the internal contribution
is (X+c+1)U + cJ at capacity. Summing the spare U over frames 2 through
411 gives 197,216 steps. The proved `rootBound` is **2,027,799,506**
with the same 59,570 blocks. The larger mP above remains valid for the
uniform budget and the replay script.

The maximum is an upper bound for either outcome. The picked branch
is already terminal by [picked_field](../../src/Top2752ScanFirst.lean#L77-L83).
Set mK = XK = 0.

## Retry

Start at the retry output of `root_run`. Strengthen
[seekAt and passAt](../../src/Top2752ScanFirst.lean#L48-L54) to carry
x28 = addr 823 through the first pass, and on all unprocessed frames
OUT = USED = outAt j and STOP = outAt j + 4 C(j) where needed.
[Frames.common](../../src/HT3FrameInstall2752.lean#L28-L39) writes
these at offsets 48, 52 and 56. Keep both halves of the word at 48,
and the low half at 56. The first-pass registers and footprint
preserve them. Retry copies x28 to x4. `Ctx.env` needs OUT, and
[Initial](../../src/TopBatchNextFull.lean#L17-L27) and
[Data](../../src/TopBatchNextData.lean#L80-L88) also need USED and STOP.
Retain the saved link and the correspondence with the flattened
subtrees throughout. The recovery traversal processes 823 down to 2
as in [batchDown](../../src/Top2752Recovery.lean#L111-L147).

[passAt.descending](../../src/Top2752ScanFlatten.lean) places the two
first-pass subtrees in the exact heap used by `recover`. The invariant
keeps the first-pass lists and cursors in pending frames. In finished
frames it tracks the old list as a prefix of `es.take done`, distinct
from the filtered indices in `use`.
[batchNode_completed and Descending.tip_batch](../../src/Top2752ScanDescend.lean)
prove this prefix property for every answer at either kind of frame
and advance the invariant through one machine tip. The representation
of finished frames in memory and the machine join are separate obligations.

Each tip uses at most 111·5+4+86 = 645 steps by
[tip_batch](../../src/Top2752ScanTipBatch.lean#L60-L67), with ≤ 5
new blocks. For an internal nonroot node the following four allowances
add.

1. **Complete the old list.** Use

       M = (2(c+X)+3)(100+8X+7c).

   The complete prefixes of the two children have lengths a ≤ L and
   b ≤ R. Their full stored lengths can reach 2L and 2R, including
   the fresh suffixes. Use [the wide loop](../../src/Top2752ScanLoopW.lean#L287-L302)
   with f = c+a+b as in `batchNode`. In `unitB`, cX+cY ≤ 2X.
   In `mu`, the unused entries and remaining prefix draws sum to at
   most f. A full parent exits in four steps. For zero cursor use
   `claim0w_all` with multiplier 2f+1. For a live cursor use
   `seek_join` and `live_have_b` (6+9), then `claimHw_all`
   with multiplier 2f+2. The spare unit covers 15.

   For that last entry, the old step t has t+1 old child entries
   between the children. The indicated entry and the first
   partners(t) opposite entries survive in the complete prefixes.
   Thus t < a+b, the cursor index is within the opposite prefix, and
   recomputing `newP` on the longer prefixes preserves the pending
   queue. [Cursor.to_batch and Descending.join](../../src/Top2752ScanFlatten.lean)
   prove the cursor conversion and the bound on the saved step. Each new
   ask extends the list by one up to c, hence costs at most c blocks
   in total. This remains true if the input was already full.

2. **Traverse the output grid.** Use G = 11+(8R+6)L.
   The two filtered output lengths m,n are bounded by L,R even if
   the stored lists are longer. Each child creates at most its capacity
   of outputs before filtering, and filtering only deletes.
   The prologue in [Next.full](../../src/TopBatchNextFull.lean#L62-L104)
   uses 10 steps for empty left or 11 to enter the first row.
   Use its prologue only. A mismatch costs eight, a row end at
   most six by [compare_one and end_row](../../src/TopBatchNextRows.lean#L78-L123).
   From row i, column k, reserve
   8((m−1−i)n+n−k)+6(m−i) for the remaining comparisons and row ends.
   This drops by eight at a column advance and six at a row change.
   Empty right lists still pay for row ends. A matching comparison can
   use the next allowance in full, leaving the redundant eight unused.

3. **Process hits.** Use H = c(7c+16+14c+58).
   Every match either reuses an old entry or appends a fresh one,
   and advances the output length by one. Stop at c, even if more
   pairs match. [hit_step](../../src/Top2752ScanUseTurn.lean#L54-L69)
   needs ≤ 7·length(F)+16 where F is the frozen complete prefix,
   of length ≤ c. In the fresh case add at most 43+7·length(es)+8+7
   by [fresh_turn](../../src/Top2752ScanUseTurn.lean#L127-L148).
   Before that append length(es) < 2c. Resume at the incremented
   column, or proceed to the filter. Use the remaining output
   capacity times this per-hit maximum in the induction. Only fresh
   turns add blocks, at most c. Charging the lookup maximum at
   every mismatching comparison would lose the bound.

4. **Filter and advance.** Once per node add A = 8c+10 by
   [Next.finish](../../src/TopBatchNextRun.lean#L54-L59). Its exit
   goes to the preceding frame or, after node 2, the root combine.

Apply [combine_root](../../src/TopBatchSearch2752.lean#L111-L117)
once, paying (8R₁+6)L₁+6 through offer or miss. Neither that search
nor filtering uses a HASH. This gives

    mR = 412·645 + Σ(j=2..411) (M+G+H+A) + (8R₁+6)L₁+6
       = 265,740 + 3,921,475,498 + 65,375,802
         + 2,513,537,298 + 464,180 + 412,807,016
       = 6,913,925,534
    BR = 412·5 + 2 Σ(j=2..411) C(j) = 117,080,    XR = 4 mR.

## Uniform budget

Use the [leaf path](../../src/LeafTreeRun.lean#L62-L76) price as a
premise on the branchwise leaf simulation. The initial twelve cycles
are outside this path. Add nine for [ports](../../src/TopCall2752.lean#L118-L126)
and at most 60,915 for [frame setup](../../src/HT3Frames2752.lean#L227-L229).
Stop before the first tip. Charge the full leaf cycle count to XL.

    mL = 29,215,287 + 9 + 60,915 = 29,276,211
    BL = 380,723,    XL = 87,035,316 + 9 + 60,915 = 87,096,240
    B  = BL + BP + BR = 557,373
    X  = XL + XP + XK + XR = 35,854,785,264
    mL + mP + mK + mR = 8,971,198,467
      ≤ 130 B + X = 35,927,243,754
    130 B + X + 507 = 35,927,244,261 < 68,719,476,736.

Here 507 = 12 + 104 + 1 + 130·3 by
[keygen_local](../../src/TopReturn2752.lean#L235-L256) and
[Budget.bound](../../src/Keygen2752.lean). The uniform choice pays both
passes in full. For the moment use the separate model comparison in
`Keygen.keygen_budget_map` and `Keygen.Local.budget_iff`.

[Replay the arithmetic](scripts/KeygenFuel2752.py) from the repository root.

    python3 -I -B docs/reduction/scripts/KeygenFuel2752.py

The replay sums the displayed formulas. Its final two lines are

    steps 8971198467 blocks 557373 aux 35854785264
    tree 35927243754 cycles 35927244261 spare 32792232475
