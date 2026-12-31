import Uniform2752ProductEntry

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame.Alias29
open Uniform2752ProductFold (Safe local_le)
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem sparse_le (B : Offers) (g : Mix.State → Nat → ℚ) (D : Sparse) (V : Page)
    (pos : ∀ j ≤ 11, ∀ s, D j s → ∀ r ≤ 48, 0 ≤ V j s r)
    (anti : ∀ j ≤ 11, ∀ s, D j s → ∀ r < 48, V j s (r+1) ≤ V j s r)
    (safe : ∀ j < 11, ∀ s, D j s → Safe D j ⟨B.payment j s,B.items j s⟩)
    (step : ∀ j < 11, ∀ s, D j s → ∀ r ≤ 48,
      StepHolds V j s r (B.payment j s) (B.items j s))
    (last : ∀ s, D 11 s → ∀ r ≤ 48, g s r ≤ V 11 s r)
    (j : Nat) (hj : j ≤ 11) (s : Mix.State) (hs : D j s)
    (r : Nat) (hr : r ≤ 48) : page B g j s r ≤ V j s r := by
  induction hj using Nat.decreasingInduction generalizing s r with
  | self =>
    change hull (g s) r ≤ V 11 s r
    exact hull_le _ _ (pos 11 le_rfl s hs) (anti 11 le_rfl s hs) (last s hs) r hr
  | of_succ j hj ih =>
    rw [page_step B g j hj]
    refine hull_le _ _ (pos j (by omega) s hs) (anti j (by omega) s hs) ?_ r hr
    intro t ht
    unfold price
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^68)).mpr
    rw [mul_comm]
    exact (local_le D j t _ (safe j hj s hs) (page B g) V ih).trans (step j hj s hs t ht)

theorem diagonal {k : Fin 3} {i : Fin 28} (A : Reentry.CellDataC k i) :
    A.diagRoot ≤ min (A.meanRoot / 2) A.feeRoot := by
  unfold Reentry.CellDataC.diagRoot Reentry.qCell
  refine le_min (min_le_left _ _) ?_
  refine (min_le_right _ _).trans ((Finset.inf'_le _
    (Finset.mem_range.mpr (by norm_num : 0 < 16))).trans ?_)
  norm_num [Reentry.CellDataC.feeRoot]

#print axioms sparse_le
#print axioms diagonal
end Uniform2754.ChainDetailed.Product.Generated
