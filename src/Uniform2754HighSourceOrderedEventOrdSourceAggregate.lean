import Uniform2754HighSourceOrderedEventOrdSourceDominate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

def aggregate (x : Nat → Nat) (b m : Nat) :=
  acc (fun i => stripe (x i) b) m

theorem aggregate_le (x : Nat → Nat) (b m : Nat) (hm : m ≤ 8) (k : Nat) (hk : k < 13) :
    field (aggregate x b m) 98 k ≤ 2^52 := by
  unfold aggregate
  rw [sum_stripe _ _ _ _ hm hk]
  exact Nat.le_trans (sum_field_lt _ _ _) (Nat.le_trans (Nat.mul_le_mul_right _ hm) (by decide))

theorem acc_le (f g : Nat → Nat) (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    acc f n ≤ acc g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [acc,acc]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self _))

theorem aggregate_bound (x w : Nat → Nat) (m j y : Nat) (hm : m ≤ 8) (hj : j < 26)
    (hx : ∀ i < m, field (x i) 49 j ≤ field (w i) 49 j)
    (hw : safe (aggregate w (j%2) m) y = true) :
    acc (fun i => field (x i) 49 j) m ≤ ceiling y (j/2) := by
  apply Nat.le_trans (acc_le _ _ m hx)
  have hk : j/2 < 13 := by omega
  have he := safe_bound hw (aggregate_le w (j%2) m hm) _ hk
  unfold aggregate at he
  rw [sum_stripe _ _ _ _ hm hk,Nat.div_add_mod] at he
  unfold ceiling
  omega

#print axioms aggregate_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
