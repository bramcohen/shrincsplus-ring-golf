import Uniform2754ChainLateProofDefs
/-!
The per-row three-part interface of the Late bill (danieljperry-c1, CH38 item (a)).

A Late row at a date `j ≥ 32` with `i + 1 ≥ 3` splits as `direct + projected + incomplete`
(`splitCell`, `Uniform2754ChainLateProofSplit.lean`).  The three parts are filled by different
people from different evidence: the direct half from ported decks (`Receipt`, c2 and greimela),
the projected half from the census input (`projectedBound`), the incomplete part from the
27..33 block.  This file is the contract between them, and it needs only
`Uniform2754ChainLateProofDefs`, so it builds on a small machine.

* `Budget` is three tick tables, one per part.
* `DirectFits`, `ProjFits`, `IncFits` are the three **named part bounds**: each part is at most
  its budget on every Late row.
* `Allocates B T` is the **allocation check**: the three budgets of a row sum to at most `T`.  It
  is decidable, so a concrete budget against a concrete `T` closes by `decide +kernel`.
* `rowOfParts` combines them: `direct + projected + incomplete ≤ T` on every Late row.

The step from this to `cell ≤ ticks` and to the bill is `splitCell` plus `Switch.fit`, done in
`Uniform2754LateRowAssemble.lean`, which needs the ticks closure.  Nothing here constrains how a
budget is produced; a part may take zero budget on rows where it vanishes.

Complete proof.  No data.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset
open scoped Classical
noncomputable section

namespace Rows

/-- The rows the Late bill quantifies over (`Switch.bill`, `Switch.fit`). -/
def Row (j : Fin 44) (i : Fin 28) : Prop := 32 ≤ j.val ∧ 3 ≤ i.val + 1

instance (j : Fin 44) (i : Fin 28) : Decidable (Row j i) := by unfold Row; infer_instance

/-- Three tick budgets per row, one for each part of the split. -/
structure Budget where
  direct : Fin 44 → Fin 3 → Fin 28 → ℕ
  proj : Fin 44 → Fin 3 → Fin 28 → ℕ
  inc : Fin 44 → Fin 3 → Fin 28 → ℕ

variable (B : Budget)

/-- **Named part bound 1**: the direct part (the deck side) fits its budget. -/
def DirectFits : Prop := ∀ j k i, Row j i → direct j k i ≤ B.direct j k i

/-- **Named part bound 2**: the projected part (the census side) fits its budget. -/
def ProjFits : Prop := ∀ j k i, Row j i → projected j k i ≤ B.proj j k i

/-- **Named part bound 3**: the incomplete part fits its budget. -/
def IncFits : Prop := ∀ j k i, Row j i → incomplete j k i ≤ B.inc j k i

/-- **The allocation check**: on every Late row the three budgets fit inside `T`. -/
def Allocates (T : Fin 44 → Fin 3 → Fin 28 → ℕ) : Prop :=
  ∀ j k i, Row j i → B.direct j k i + B.proj j k i + B.inc j k i ≤ T j k i

instance (T : Fin 44 → Fin 3 → Fin 28 → ℕ) : Decidable (Allocates B T) := by
  unfold Allocates; infer_instance

/-- **The row bound from its three parts.** -/
theorem rowOfParts (T : Fin 44 → Fin 3 → Fin 28 → ℕ) (hA : Allocates B T)
    (hD : DirectFits B) (hP : ProjFits B) (hI : IncFits B)
    (j : Fin 44) (k : Fin 3) (i : Fin 28) (h : Row j i) :
    direct j k i + projected j k i + incomplete j k i ≤ (T j k i : ℚ) := by
  have a : ((B.direct j k i + B.proj j k i + B.inc j k i : ℕ) : ℚ) ≤ T j k i := by
    exact_mod_cast hA j k i h
  push_cast at a
  linarith [hD j k i h, hP j k i h, hI j k i h]

/-- Budgets can be moved between parts freely: only the row sums meet `T`.  A part that is
known to vanish on a row may take zero there. -/
theorem allocates_mono {T T' : Fin 44 → Fin 3 → Fin 28 → ℕ} (hA : Allocates B T)
    (h : ∀ j k i, Row j i → T j k i ≤ T' j k i) : Allocates B T' :=
  fun j k i r => (hA j k i r).trans (h j k i r)

#print axioms rowOfParts

end Rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
