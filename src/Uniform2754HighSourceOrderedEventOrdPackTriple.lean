import Uniform2754HighSourceOrderedEventOrdPackDigit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (m n : ℕ) (f g v : ℕ → ℕ)

def coeff (d : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), ∑ k ∈ range (m+n+1),
    if d = i+j+k then f i * g j * v k else 0

def product (B : ℕ) :=
  vector B (m+1) f * vector B (n+1) g * vector B (m+n+1) v

theorem expand (B : ℕ) :
    product m n f g v B = vector B (m+n+(m+n)+1) (coeff m n f g v) := by
  unfold product vector coeff
  simp only [sum_mul]
  rw [sum_comm (s := range (m+n+(m+n)+1))]
  apply sum_congr rfl
  intro i hi
  simp only [mul_sum,sum_mul]
  conv_lhs => rw [sum_comm]
  rw [sum_comm (s := range (m+n+(m+n)+1))]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm (s := range (m+n+(m+n)+1))]
  apply sum_congr rfl
  intro k hk
  have h : i+j+k < m+n+(m+n)+1 := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    have := mem_range.mp hk
    omega
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,if_pos h,pow_add]
  ring

#print axioms expand
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
