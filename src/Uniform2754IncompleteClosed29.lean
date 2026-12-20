import Uniform2754IncompleteSeed29
import Uniform2754IncompleteCap
import Uniform2754IncompleteEntry32
/-!
The two-block suffix fold with its named inputs closed (judeallred-f1, CH40b).

`reach32_closed`, `entry32_closed` and `entry28_closed` are `IncompleteTop32.reach32`,
`IncompleteEntry32.entry32_le` and `IncompleteEntry28.entry28_le` with the seed `IncompleteSeedForm.virt` (the closed form, bounded by
`IncompleteSeed29.hv`) and the capacity function `IncompleteCap.cap` (`IncompleteCap.capOk`).  No
hypothesis about a seed or a capacity function is left; the blocks are the two law blocks on the
groups read from `cap`.

**Status of the links.**  `FeesAreInvoice` is proved in `IncompleteFeesLink.fees_eq`, and
`SeedIsTerminal` for at most 28 labels in `IncompleteSeedLink.seed_terminal` (against
`Alias29PinAllTable.table8`); and `CapIsCapacity` at the thirteen points the slots read in
`IncompleteCapLink.cap_capacity` (against `Alias29WaveSpan.span`).  All three need a tree with the
generated tables, so this module does not import them.  Still named: `SeedVirtual29` (the diagonal
`k + h = 29` of the seed) and `IncompleteProcessFold` (the process against the fold), both stated
in `IncompleteSeedLink`.

**Outside links.**  Three things are not proved by these theorems.  Each is a link from this table
layer (task CH40b, the Incomplete line of D2) to the rest of the chain, named here so that the
chain audit can track it.

* `SeedIsTerminal`: the terminal value of the suffix process with `k` specified centers and `h`
  further ordered names at cut 36 is at most `IncompleteSeedForm.virt k h`.  `virt` transcribes the
  exact evaluation of the source script `alias29_exact8.py` at `N = 29` (output
  `alias29_virtual.csv`); the chain statement it stands for is the terminal price of the alias pin
  chain, the statement that script evaluates.  No Lean statement here or in the imports relates
  `virt` to the process.
* `FeesAreInvoice`: the fifteen values `IncompleteSeedForm.invoice d m` are those of
  `Alias29PinAllInvoice.invoice d m`, the fee table whose chain statement is
  `Alias29PinAllInvoice.mergedEq` (`6^m * firstCond d m = invoice d m / 1020^(1+d+m)` for
  `d + m ≤ 4`).  They are restated because that module's import closure reaches generated tables
  this repository leaves out.  Closing the link is one `decide` in a tree that has both modules.
* `CapIsCapacity`: `IncompleteCap.cap q t w` bounds the number of fully reconstructed sites in a
  window of `w` consecutive sites at level `t` under load `q`.  `cap` transcribes `cap(q, t, w)` of
  `deep_shapes.py`; the chain statement it stands for is the capacity bound behind the interval
  recurrence of the minimal-cover family for first misses 36 to 40.  Only its arithmetic is in
  Lean (`IncompleteCap.total_fixed`, `IncompleteCap.capOk`).
-/
namespace Uniform2754.IncompleteClosed29

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteWordEval IncompleteTopEval IncompleteLaw
  IncompleteSeedForm IncompleteSeed29 IncompleteTop32 IncompleteEntry28 IncompleteEntry28Data IncompleteCap

/-- **The cut-32 step, closed.** -/
theorem reach32_closed (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups cap 32 28 29)) :
    Reach (fun b => kernel (blocks b)) [32] (seed virt) Top32 :=
  reach32_virt cap capOk blocks h32

/-- **The entry of the one-block fold at cut 32, closed.** -/
theorem entry32_closed (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups cap 32 28 29))
    (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w (foldVal (fun b => kernel (blocks b)) [32] (seed virt))
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look IncompleteEntry32Data.E32 I J : ℚ≥0) / 2 ^ 120) :=
  IncompleteEntry32.entry32_le cap capOk virt hv blocks h32 w

/-- **The entry of the two-block fold, closed.** -/
theorem entry28_closed (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups cap 32 28 29))
    (h28 : blocks 28 = block28 29 (groups cap 28 28 29)) (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w (foldVal (fun b => kernel (blocks b)) [32, 28] (seed virt))
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E28 I J : ℚ≥0) / 2 ^ 120) :=
  entry28_virt cap capOk blocks h32 h28 w

#print axioms reach32_closed
#print axioms entry32_closed
#print axioms entry28_closed

end Uniform2754.IncompleteClosed29
