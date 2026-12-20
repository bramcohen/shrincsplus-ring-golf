import Uniform2754HighSourceOrderedEventOrdSourceShift
import Uniform2754HighSourceOrderedEventOrdSourceLanes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem sum_field_lt (x : Nat → Nat) (m j : Nat) :
    acc (fun i => field (x i) 49 j) m ≤ m * 2^49 := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [acc,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 2^49)))

theorem sum_stripe (x : Nat → Nat) (m b k : Nat) (hm : m ≤ 8) (hk : k < 13) :
    field (acc (fun i => stripe (x i) b) m) 98 k =
      acc (fun i => field (x i) 49 (2*k+b)) m := by
  rw [acc_field]
  · simp only [stripe_eq _ _ _ hk]
  intro j hj
  have hj' : j < 13 := Nat.lt_of_le_of_lt hj hk
  simp only [stripe_eq _ _ _ hj']
  exact Nat.lt_of_le_of_lt (sum_field_lt _ _ _)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) (by decide))

#print axioms sum_stripe
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
