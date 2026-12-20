import Uniform2754HighSourceOrderedEventOrdIntegerPolynomial
import Uniform2754HighSourceOrderedEventOrdPackDigit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
variable {D : ℕ} (S : Res)

def markerWord (B : ℕ) : List (Days4 D) → ℕ
  | [] => 1
  | R :: rs => (point S R 0 + point S R 1*B) * markerWord B rs

theorem markerWord_eq (B : ℕ) (rs : List (Days4 D)) :
    markerWord S B rs = vector B (rs.length+1) (coeff S rs) := by
  induction rs with
  | nil => simp [markerWord,vector,coeff]
  | cons R rs ih =>
    rw [markerWord,ih,List.length_cons,add_mul]
    simp only [vector,coeff,add_mul,sum_add_distrib]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [coeff_degree S rs _ (Nat.lt_succ_self _)]
      simp only [mul_zero,zero_mul,add_zero,mul_sum,mul_assoc]
    conv_rhs => rw [sum_range_succ']
    simp only [ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,zero_mul,
      add_zero,mul_sum,pow_succ']
    apply sum_congr rfl
    intro i _
    ring

theorem markerWord_read (B : ℕ) (rs : List (Days4 D)) (h : markerWord S 1 rs < B)
    (i : ℕ) (hi : i ≤ rs.length) : markerWord S B rs / B^i % B = coeff S rs i := by
  rw [markerWord_eq] at h ⊢
  exact digit _ (by omega) h

#print axioms markerWord_read
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
