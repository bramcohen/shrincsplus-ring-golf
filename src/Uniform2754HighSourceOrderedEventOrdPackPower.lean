import Uniform2754HighSourceOrderedEventOrdPackDigit
import Uniform2754HighSourceOrderedEventOrdBinomialSelect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

def chooseWeight (a b m i : ℕ) := m.choose i * a^(m-i) * b^i

theorem power (B a b m : ℕ) :
    (a+b*B)^m = vector B (m+1) (chooseWeight a b m) := by
  rw [add_comm,add_pow,vector]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,chooseWeight,Nat.cast_id]
  ring

def paired (m n x y u v d : ℕ) :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
    if d = i+j then chooseWeight x y m i * chooseWeight u v n j else 0

theorem power_pair (B m n x y u v : ℕ) :
    (x+y*B)^m * (u+v*B)^n = vector B (m+n+1) (paired m n x y u v) := by
  rw [power,power]
  unfold paired vector
  simp only [sum_mul]
  rw [sum_comm (s := range (m+n+1))]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,sum_comm (s := range (m+n+1))]
  apply sum_congr rfl
  intro j hj
  have hd : i+j < m+n+1 := by have := mem_range.mp hi; have := mem_range.mp hj; omega
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,if_pos hd,pow_add]
  ring

#print axioms power_pair
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
