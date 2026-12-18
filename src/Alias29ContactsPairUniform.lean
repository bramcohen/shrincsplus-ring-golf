import Alias29ContactsPairRollCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11500

def flat (D : Bool → Bill) := ∀ i j w, D true i j w = D true i j (origin w.k)
variable {D : Bool → Bill} (f : flat D)
include f

theorem nextFlat (blast burst d : ℕ) (i j : Bool) (w : Window) :
    nextBill blast burst true D d i j w = D true i j (origin w.k) := by
  rw [nextBill,show route blast burst true d w.k=true by rfl,f]
  rfl

theorem broadTotal (u b q blast burst d : ℕ) (i j : Bool) (w : Window)
    (n : Bool → ℕ) (coarse : Bool) :
    subtotal u b q w i j n (nextBill blast burst true D d) coarse =
      subtotal u b q (origin w.k) i j n (nextBill blast burst true D d) coarse := by
  simp only [subtotal,nextFlat f,advanceWindow,origin]

theorem broadDynamic (u b q s blast burst cut : ℕ) (i j : Bool) (w : Window) (e l : ℕ) :
    dynamic u b q s blast burst cut true D i j w e l ≤
      dynamic u b q s blast burst cut true D i j (origin w.k) e l := by
  unfold dynamic scheduleAt
  rw [broadTotal f]
  change (if w.k+w.x+e+l ≤ q then _ else 0) ≤
    (if w.k+0+e+l ≤ q then _ else 0)
  split_ifs
  · exact le_rfl
  · omega
  · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_rfl

theorem broadRow (u b q s blast burst cut : ℕ) (i j : Bool) (w : Window) :
    row q (branchBase true w u b q) (branchCode true w u b q) (branchDen true u b)
      (dynamic u b q s blast burst cut true D i j w) ≤
    row q (wideBase (q-w.k)) (wideCode q (q-w.k)) 2048
      (dynamic u b q s blast burst cut true D i j (origin w.k)) := by
  apply sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (broadDynamic f _ _ _ _ _ _ _ _ _ _ _ _)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
#print axioms broadRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
