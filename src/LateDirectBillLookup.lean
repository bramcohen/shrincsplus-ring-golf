import LateDirectBillRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast.Bank
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {A : Run.Charges} {K : Run.Directory} {M : Run.Map} {n b : Nat}
  {F : Bool → Nat → Nat → Nat} {G : Bool → Run.State → Nat}

theorem pooled_test (ok : A.pooledTest n F = true) (i : Bool) (k r : Nat) (h : k+r ≤ n) :
    F i k r ≤ A.base n i k r := by
  unfold Run.Charges.pooledTest at ok
  have p := every_ok (every_ok ok k (by omega)) r (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  cases i
  · exact p.1
  exact p.2

theorem compare_ok {v : Nat} {d : Option Nat} {x : Nat}
    (eq : d = some v) (ok : Run.compare d (fun y => decide (x ≤ y)) = true) : x ≤ v := by
  rw [eq, Run.compare] at ok
  exact of_decide_eq_true ok

theorem detail_test (ok : A.detailTest K M n G = true) (i : Bool) (w : Run.State) (v : Nat)
    (h : A.access K M b n i w = some v) : G i w ≤ v := by
  simp only [Run.Charges.access,Run.arg_eq] at h
  split at h
  · next pick =>
    unfold Run.Charges.detailTest at ok
    have p := every_ok ok _ pick.1
    simp only [pick.2,Bool.and_eq_true] at p
    cases i
    · exact compare_ok h p.1
    exact compare_ok h p.2
  contradiction

theorem bounded_min {x y p : Nat} (o : Option Nat) (h : x ≤ p)
    (t : ∀ v, o = some v → y ≤ v) : min x y ≤ min p (o.getD p) := by
  have left := Nat.le_trans (Nat.min_le_left x y) h
  refine Nat.le_min.mpr ⟨left,?_⟩
  cases o with
  | none => exact left
  | some v => exact Nat.le_trans (Nat.min_le_right x y) (t v rfl)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
