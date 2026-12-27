import Uniform2752WalkGuardReindex

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.3 of the note Uniform2754WorkerThreeWalkGuard: for `q ≤ 28` there are at most
`4·29³ < 2^17` valid rows `(k,i,g,F,G)` (`rowsAt_card`). -/
namespace WarmCore.Intake.Light
open Finset

theorem rowsAt_card (q : Nat) (hq : q ≤ 28) : (rowsAt q).card ≤ 2 ^ 17 := by
  have h1 : (rowsAt q).card ≤
      (range (q + 1) ×ˢ range (q + 1) ×ˢ range (q + 1) ×ˢ range 2 ×ˢ range 2).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simp only [Finset.card_product, Finset.card_range] at h1
  have h2 : q + 1 ≤ 29 := by omega
  refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul h2 (Nat.mul_le_mul h2
    (Nat.mul_le_mul h2 (Nat.le_refl _)))) ?_)
  decide

#print axioms rowsAt_card
end WarmCore.Intake.Light
