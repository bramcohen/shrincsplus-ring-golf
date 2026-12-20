import Uniform2754HighSourceOrderedEventOrdSourceGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem split_acc (f : Nat → Nat) (m D : Nat) :
    acc f m = acc (fun i => f i % D) m + D * acc (fun i => f i / D) m := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    simp only [acc,Nat.mul_add,ih]
    have h := Nat.mod_add_div (f m) D
    omega

theorem acc_div_mod (f : Nat → Nat) (m D : Nat)
    (h : acc (fun i => f i % D) m < D) :
    acc f m / D = acc (fun i => f i / D) m ∧
    acc f m % D = acc (fun i => f i % D) m := by
  have hd : 0 < D := Nat.zero_lt_of_lt h
  rw [split_acc f m D,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

#print axioms acc_div_mod
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
