# Keygen 2752 leaf simulation

This is the math for the leaves field of [KeygenTie.Tie](../../src/Top2752KeygenTie.lean).
**From main** denotes an existing result or direct specialization.
**New** denotes a proof obligation. Use the keygen image, b = 0x1148
and seed = `seed128 sk`. Start at t in `TopCall.Leaves b u t` with
the specified `Keygen.Invocation` ending at u. The first twelve
instructions have already run.

**New.** Prove the following for every such t by composing
[SimRun](../../src/Alias29Sim.lean) prefixes.

    SimRun image t (Top.leaves sk) mL (fun z ls c =>
      c.blocks ≤ BL ∧ c.cycles ≤ 130 * c.blocks + XL ∧ Seek ls z)

    mL = 29276211,    BL = 380723,    XL = 87096240.

Use `seekAt ls z` strengthened with x28 = addr 823 and the initial
output headers for [recovery](KeygenRecovery2752.md). The returned
ls contains all marks. The memory assertion only needs the exported
triples and the state required to start the scan.

## What must be branchwise

**From main.** [LeafAll.tree](../../src/LeafTreeRun.lean) gives the
entire leaf trace and preserves the link and index words.
[HT3Triple.leaf](../../src/HT3KeygenLeaf.lean) identifies one export
from the coefficient table. [HT3Coeff.leaf_eq](../../src/HT3CoeffWalk.lean)
identifies a leaf in the evaluated walk. [HT3Triple.keygen](../../src/HT3KeygenTriples2752.lean)
combines these facts through port setup. [Top.leaves_blocks](../../src/Top2752Blocks.lean)
counts the blocks. Each of these statements fixes h.

**New.** `Runs m h` equates interpreter evaluations at that h for
every remaining fuel. A `SimRun` proof must supply the identical query
to both computations and continue for every answer at each occurrence.
A choice of h for the complete path need not exist. In particular,
the state equalities obtained by evaluating two traces at fuel zero
in `HT3Triple.from_table` and `HT3Triple.leaf` cannot join separate
whole-chain or whole-leaf proofs here. Produce the control, memory,
value and price facts on the same branch. Replace the h-indexed
`Chain.body`, `Via`, `Outcome.trace`, `Group.trace` and `Part.trace`
by induction postconditions carrying their needed projections.

Use the actual [Top.walk](../../src/Top2752Leaves.lean) recursion.
At leaf f the input to the induction is a prefix L of length f,
the current co, and a machine satisfying the following conditions.

* For i < f, `HT3Marks.Triple` at i holds for `Top.triple L[i]`.
  Preserve x1, x2, the seed words at 16,24, the saved link and index
  at 0xb2000,0xb2008, and the tree word zero at 0x2008.
* Write f = 12g+j with j < size(g) = min(12,412−12g). For j = 0
  require `TreeLeaf.Ready (prologue .keygen)` and `TreeLeaf.Seed`.
  There is no condition on co. For j > 0 require `LeafAll.Entry`
  at g,j and a witness X with `HT3Coeff.Table` at g,X and
  co = coefsOf (digits g) X.
* At f = 412 replace the entry condition by return through x1,
  x3 = triples 412 and x4 = 412. Here `LeafMark.triples` is an
  address. `Top.triples` maps the function triple over a list.

The induction on 412−f simulates `walk sk (412−f) f co`. Its result
ys has length 412−f and the final records describe L ++ ys. At zero
use the pure empty list. At a successor bind refresh, leafMarks and
the suffix in that order. For the suffix use L ++ [m] and the new
co, then return m :: ys. Associativity gives the record assertion.
This supplies the role of `leaf_eq` on each branch by construction.

## Prologue and refresh

**From main.** `Invocation.index`, `ret`, `key` and
[Leaves.seed](../../src/TopCall2752.lean) give the seed and, by
`Leaves.regs`, x11 = 0. The saved words are 0x1020 and zero.
The PC is b+0x5fc = 5956 and x1 = b+0x10. `TreeLeaf.start` with
`LeafAll.prf_at` takes seven steps and cycles, sets up group zero
and preserves the seed for `Seed.of_words`. Use `SimRun.steps_then`.

**From main.** At j = 0 use [LeafAll.through](../../src/LeafPrfBridge.lean).
It already simulates `TreeLeaf.queries seed g` on every branch
via `TreeLeaf.run_group` and the deterministic conversion. Its
postcondition retains the intermediate `Coefficients`, `Preserved`,
`Converted` and exact `throughCost`. Apply
[converted_for](../../src/HT3CoeffTable.lean) with m = .keygen.
For the actual answer list as this gives `Table` with X = joinAns as,
while `Converted.first` gives entry at g,0.

**New.** Unfold `refresh` and `coefsM`. At 12g the ordered
`seqM` requests are exactly `wirePrfHt 3 0 g j seed` for indices
0 through size(g), with digits(g) = 2 size(g)+1. Map the result
of `through` to coefsOf (digits g) (joinAns as), retaining as
existentially. This is the program-level calculation behind
`HT3Coeff.ideal`. At j > 0 refresh returns co with zero cost.
Preserve every earlier triple by `Preserved.frame` and
`Converted.frame`. The packet, answer buffer at 0x4000 and
coefficient slots at 0x5000 are separate from those records.
For 0x2008 use the table's tree field explicitly.

## A single leaf

### From the table to a chain

**From main.** As in `HT3Triple.leaf`, use `leaf_start` and
`digit_range` to obtain `AtChain` at d = 0 and `Inputs` with
N = digits(g), X and f % 12 = j. The endpoint list es starts empty.
For each d < 22, [LeafAll.prepare](../../src/LeafAllChain.lean)
takes 22+46N steps and 25+67N cycles and supplies the setup
`ChainExit` and `Ready` at step zero.

**New.** At d maintain `AtChain`, `Inputs` and `Ends s d es`,
where es consists of the last marks of exactly the preceding d
chains in order. Factor the proofs of `Inputs.initial_mode` and
`Inputs.context_mode` in [HT3MarksStart](../../src/HT3MarksStart.lean)
through the setup fields alone. In particular use `ChainExit.values`
at L_MAX·(f % 12)+d+1. This gives
`HT3Triple.Active` at k = 0 with x = startOf co f d without
requiring a completed `Chain`.

### One query and its continuation

**New.** Replace [HT3Triple.round](../../src/HT3KeygenRound.lean)
by a `SimRun` for `hQuery (Top.stepQuery f d k es x)` when
k < last d. Return the raw answer a with `Active` at k+1 for
`chainNodeOf a`, registers preserved outside `Fold.modified`,
memory preserved on `LeafMark.Outside .keygen`, and the exact price.
The following ingredients are **from main**.

1. Use `mark` in keygen mode, then `route_packet` to form the
   packet from the current node and earlier endpoints. The keygen
   mark test takes one instruction and stores no mark.
2. In [answer_packet](../../src/HT3MarksRound.lean) keep the
   ordinary `header_tree` steps. Its query equality followed by
   `Packet.query` identifies the actual hash input with the exact
   `Top.stepQuery`, including the fold pair for d ≥ 13. The bound
   k < 128 follows from `last`. Use `mkQuery_blocks` for one block.
3. At the ECALL use `SimRun.of_hash` with the fetch, mode, validity
   and input equalities. For each a the state is `writeHash u a`.
   Use `answer_run` on that a and `FoldRound.Represents.parts`
   to get the next node registers. Transport the context, ports
   and step register as in `round`.

**New.** Retain exact cycles and the whole outside frame.
`route_packet` existentially hides cycles and only states memory
preservation on the retained bank. One way to recover both facts
locally is to keep the ordinary steps before and after this one
ECALL. For a given answer a, these steps and `execute_hash` give
a one-round `Runs` for the constant function returning a. Compare
at fuel zero with `Fold.one` for d ≥ 13 or the plain `one` proof in
[LeafMarkPlain](../../src/LeafMarkPlain.lean) for d < 13. The latter
is private, so reproduce its short argument or expose a wrapper.
The step counts agree by `Retained.extra` and `Fold.roundSteps`.
Equality of the two charged zero-fuel executions gives both the
state and cycles, hence the register and outside-memory facts.
This comparison is local to one call and imposes no relation
between answers at different calls. The branchwise simulation
itself comes from step 3.

The plain round costs 22 steps and 24+130 cycles. For d = 13+i
add `Fold.steps i k` and `Fold.cycles i k`, respectively. Every
round adds one call and one block.

### Chain and leaf exits

**New.** Induct on n with k+n = last d for `Top.chain f d es k n x`.
At zero use `LeafMark.terminal` and return [x] with no query.
Its `Finished` gives control, frame and slot writes. The endpoint
value follows by the register calculation of `HT3Triple.terminal`
on the same ten steps and thirteen cycles. At a successor bind the
round, recurse on `chainNodeOf a` and prepend x. The suffix is
nonempty, so its last element is unchanged. Keep `Complete` for
the terminal state relative to the chain's starting state by
composing the register and frame clauses. Sum prices by
`Fold.exact_price` and `chainPrice`, with last d = width d−1.

**New.** For `Top.chains` induct on 22−d. Append the last element
of the returned chain to es, then bind the remaining chains and
cons the entire chain onto their result. Use the frame argument
of `Chain.keep` for earlier endpoint slots and the projections in
`Inputs.next_mode`, `Ends.extend_mode` and `LeafAll.one` for the
next inputs, endpoints and control. Only setup and completion
fields are needed. At d = 22 this gives `Ends` for `Top.endpoints m`
and the dispatch PC for the same leaf m.

**From main.** `dispatch` and `HT3Marks.exported` give the triple
of endpoints 19,20,21 at record f. The dispatch control fields
supply the next destination, leaf number, offset and PC.

**New.** Retain the `Outcome` fields for control, registers and
`OutsideLeaf` directly from this run. The nine exported words
occupy [0x80000+72f,0x80000+72(f+1)), disjoint from each earlier
record. Transport the earlier triples word by word as in
`LeafAll.leaves`. Within the group use `Outcome.next_leaf` and
`Table.follow`'s field calculations, preserving the same X.
At j+1 = size(g) and g < 34 use the calculations of
`Outcome.next_group`, `Group.ready` and `Part.next` to restore
`Ready` and `Seed` at g+1. The final group has four leaves.
Its last dispatch returns through x1 with the low bit cleared,
hence to b+0x10. Compose frames as in `Groups.frame` and
`Returned.saved`, in particular preserving both saved words.

## From the last export to Seek

**From main.** `TopCall.Code.ports` takes nine steps and cycles to
0x117c, restores x3 = 0xb2000, loads the saved index zero into
the packet at 0x2008 and sets the hash ports. Its only other store
is at 0xb2010. [Frames.keygen](../../src/HT3Frames2752.lean)
takes k steps and c cycles with k ≤ c ≤ 60915. `Exit` supplies
PC 0x137c = b+4·141, x4 = x6 = addr 1, x7 = x26 = 0, x27 = 131
and x28 = 0x9edc0 = addr 823. Its register exclusions retain
x3,x5,x10,x11,x12. `Heap.outside` preserves memory off the frames.

**New.** Apply both deterministic suffixes with `SimRun.then_steps_var`.
All exported words are below 0x80000+72·412, below the first frame
at 0x92040. The saved link lies above the last frame. The packet
word lies below the first. This gives `TopCall.Saved`, `TopHash.Ports`
and the tree and leaf clauses of `Ctx`. For tips 412..823,
`leafOf j` equals `Frames.leafNo j` and lies below 412 by the
split at 512. Use the length of ls to rewrite
`(Top.triples ls).getD (leafOf j) default` to the exported value.

Apply [Heap.readback](../../src/HT3FrameRead2752.lean) for j = 1..823.
`static_of_fields` finishes `Ctx`. From
[fields_words and Rep.init](../../src/Top2752ScanRep.lean) obtain
the two empty subtree representations via `root_nodes`. For the
root use zero STEP and CUR and two empty lists for `Cursor`,
empty-list twins for x26, and the root disjunct of `Open`.
This gives the `At` of [seekAt](../../src/Top2752ScanFirst.lean).
Also keep `Fields.out`, `used` and `stop` as natural halves,
using `read_frame` and `out_facts` to remove the truncations.
They give OUT = USED = outAt j and STOP = outAt j + 4 C(j)
with C the frame capacity.

## Cost on each branch

**From main.** Use `chain_prices`, `leafSteps`, `leafCycles`,
`exitCost`, `full_cost`, `short_cost` and `tree_prices` as arithmetic
identities. There are 41 + 21·42 = 923 chain calls per leaf.
For N digits the ordinary leaf including the 22-instruction dispatch
costs

    steps  = 24 + (22 + 46 N) · 22 + 35535
    cycles = 24 + (25 + 67 N) · 22 + 39676 + 130 · 923.

**New.** In the walk induction budget the suffix by the sum over
its remaining leaves, adding `throughCost` only at j = 0. The last
dispatch in a group adds two steps and cycles for g < 34, three
for g = 34. All prices are independent of the answers. Use
`SimRun.bind` and `ExecCost.add` to retain these sums on each branch.

| Groups | N | Leaves per group | Refresh and conversion steps / cycles | Total steps per group | Total cycles per group | Blocks per group |
|---|---:|---:|---:|---:|---:|---:|
| 0..33 | 25 | 12 | 117362 / 173645 | 853480 | 2538727 | 11089 |
| 34 | 9 | 4 | 16353 / 24564 | 196960 | 718591 | 3697 |

Thus the tree including the seven-step prologue costs

    7 + 34 · 853480 + 196960 = 29215287 steps
    7 + 34 · 2538727 + 718591 = 87035316 cycles
    34 · 13 + 5 + 412 · 923 = 380723 blocks.

Add nine and 60915 to the first two lines for ports and frames.
There are no further leaf queries. This gives mL and BL and even
cycles ≤ XL, hence the required inequality with 130·blocks added
on the right as in [the uniform fuel account](KeygenFuel2752.md).
