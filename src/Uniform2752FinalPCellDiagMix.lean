import Uniform2752FinalPCellDiagFirst

/-! Statement and proofs; built by the lead before landing.

Statement first. With `quoteMix P A q' k i := if (k,i) ∈ A then quoteFirst P k i / 2 else q' k i` (`P : Plan`, `A : Set (Fin 3 × Fin 28)`,
`q' : Rates`):
`cellDiag_mix {P : Plan} (h : Certified P) (A : Set (Fin 3 × Fin 28)) (q' : Rates)
  (hq : forall k i, (k,i) notin A -> (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <= q' k i) :
  forall k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <= quoteMix P A q' k i`.
So the aligned half (`A` = the 44 aligned cells, value `quoteFirst P k i / 2`) and the Product table `q'` combine into one `quoteDiag := quoteMix P A q'`;
`q'` is needed only off `A`.

Adapted from Uniform2752FinalPCellDiagFirst (`cellDiag_first`); changes: none beyond a case split on membership of `A`. No numeric input.
Joint satisfiability: the two hypotheses `Certified P` and `hq` are independent; `hq` holds for `q' = 0`-free tables whenever the per-cell
averages are bounded, e.g. for `q' k i := cell average itself` (then `hq` is `le_rfl`), so the statement is not vacuous.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

def quoteMix (P : Plan) (A : Set (Fin 3 × Fin 28)) (q' : Rates) : Rates := fun k i =>
  if (k,i) ∈ A then quoteFirst P k i / 2 else q' k i

theorem cellDiag_mix {P : Plan} (h : Certified P) (A : Set (Fin 3 × Fin 28)) (q' : Rates)
    (hq : ∀ k i, (k,i) ∉ A →
      (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ q' k i) :
    ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      quoteMix P A q' k i := by
  intro k i
  unfold quoteMix
  by_cases hA : (k,i) ∈ A
  · rw [if_pos hA]
    exact cellDiag_first h k i
  · rw [if_neg hA]
    exact hq k i hA

#print axioms cellDiag_mix
end
end Short2755.Primary.RootGame.Alias29.Reentry
