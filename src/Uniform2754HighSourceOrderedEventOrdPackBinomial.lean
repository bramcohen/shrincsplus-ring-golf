import Uniform2754HighSourceOrderedEventOrdPackPower

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

def pairRead (B m n x y u v d : ℕ) :=
  (x+y*B)^m * (u+v*B)^n / B^d % B

theorem pair_read {B m n x y u v d : ℕ} (h : (x+y)^m * (u+v)^n < B)
    (hd : d ≤ m+n) : pairRead B m n x y u v d = paired m n x y u v d := by
  rw [pairRead,power_pair]
  apply digit _ (by omega)
  rw [←power_pair,mul_one,mul_one]
  exact h

theorem normalized (x y m d D : ℕ) :
    binWeight (x / (D:ℚ)) (y / (D:ℚ)) m d = (chooseWeight x y m d : ℚ)/D^m := by
  unfold binWeight chooseWeight
  by_cases hd : d ≤ m
  · push_cast
    rw [div_pow,div_pow,←mul_div_assoc (m.choose d : ℚ),div_mul_div_comm,←pow_add,Nat.sub_add_cancel hd]
  simp [Nat.choose_eq_zero_of_lt (by omega : m < d)]

theorem paired_sum (m n x y u v d : ℕ) :
    paired m n x y u v d =
      ∑ i ∈ range (m+1), chooseWeight x y m i *
        (if i ≤ d then chooseWeight u v n (d-i) else 0) := by
  unfold paired
  apply sum_congr rfl
  intro i _
  by_cases hi : i ≤ d
  · simp only [show ∀ j, d = i+j ↔ j = d-i from fun _ => by omega,
      sum_ite_eq',mem_range,if_pos hi]
    split
    · rfl
    simp [chooseWeight,Nat.choose_eq_zero_of_lt (by omega : n < d-i)]
  simp [hi,show ∀ j, d ≠ i+j from fun _ => by omega]

#print axioms paired_sum
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
