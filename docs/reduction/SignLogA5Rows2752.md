# Permission through the two owner row executions

## The header carried by a row

In Signer.Scan.RingRows use the common frame to carry the owner
position once per row fragment. The argument of the implication is
deliberately outside the original execution theorem. The same fragment
can be composed before specializing to a place.

```lean
def RowHeader (s : MachineState) (p : Place) : Prop :=
  (s.getMem 4096).toNat = 256 * Packets.pos p + 231

structure Stamped (h : Hash) (s t : MachineState) (b o : ℕ) : Prop where
  bill : Charge h s t b o
  frame : Frame s t
  trace : ∀ p, RowHeader s p → ∃ i, good h ownerStop (.leaf p) s t i ∧ i ≤ b+o

theorem Stamped.trans (a : Stamped h s t b o) (z : Stamped h t u c d) :
    Stamped h s u (b+c) (o+d)
```

Use the same endpoints as Charge. Transport the premise to the next
entry by Frame at 4096. Concatenate using goodTrans and add lengths.
An ordinary window has the empty list by short_run and drySteps.
At a row ECALL the port fixes the input address 4096 and length 64.
Use hashInput_eq_mkQuery with the actual eight words. Word zero has
low byte 231 and quotient pos p, so ring_permitted applies. The answer
writes outside the header. Apply these rules at the three ECALLs at
pc 113, pc 157 and pc 182. In each case the header setup frames 4096,
and reading the answer leaves memory unchanged.

## The synchronized induction

Use the following strengthened version of Twin.descend. A pair of
Stamped proofs is required on the same endpoints as Descended.

```lean
theorem descendStamped (h : Hash) (k : ℕ) (hk : k ≤ 44)
    (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v ∧
      Stamped h s u (blocks s d k) (allowance k (blocks s d k)) ∧
      Stamped h t v (blocks s d k) (allowance k (blocks s d k))
```

Keep the strengthened charge on both sides until the last projection.
In launch, preserve the header by Hold in the three entry steps, then
use either the seed fragment or the gather Hold and pair fragment.
In the chain induction use both marks' Hold and the memory equality
for the serial comparison. On zero remaining links that finishes.
Otherwise append the link fragment and recurse at the decremented
serial. Saving a column has Frame from commit. Assemble columns by
induction on their number, then bracket them by the row setup and swap,
both memory-preserving. In the induction on k use the first frame's
blocks_eq to express the remaining debit at the original entry.
The same proof supplies the copied siblings and labels, because the
underlying Descended is projected from these strengthened witnesses.

## Entering and leaving the rows

The paid Ring gives the word at 4320 by fields and packed_pos. Expanding
Keys.pos gives Packets.pos. SameInputs transfers it to the model.
Ordinary.head sets the header to the word shifted left eight and OR 231.
Since the position is below 2^48 the shift cannot wrap. Metadata is
ordinary. For row copy use the 10-instruction cursor induction in
charge_walk keeping exact empty prefixes. Preserve the copy endpoints,
including the stack, flags and disjoint low words. Apply the same
argument to menu clear and dispatch. Ordinary costs 32853187 and 28099
sum to 32881286. The physical log words and seed words are outside
the metadata, row, copy and installation stores. The exact remaining
branch of the paired traversal starts at the two first seeks.

## Budget composition at the paired cut

Generalize pairedCounted to two residual budgets L,R by replacing
the right cycle limit by R. Prepending prefixes of lengths i,j with
a physical LowerFrame and countFrame and an isolated good witness
takes budgets L+i,R+j. On failure compose the frames at the same
middle state. On success there is no frame obligation. After the
one-instruction model jump and both row paths of at most 33688579
instructions, sufficient budgets for the search are 666311421 and
CYCLE_LIMIT - 33688580. On each side the sum with the respective
prefix is within the original limit. The physical 359 steps at the
bottom reveal are accounted separately by ownerBodyFromPair.
