import Uniform2754HighSourceOrderedEventOrdMarkerPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (S : Res)

def polynomial : List Schedule → ℕ → ℚ
  | [], i => single 0 i
  | R :: rs, i => column S R 0 * polynomial rs i +
      if i = 0 then 0 else column S R 1 * polynomial rs (i-1)

theorem degree (rs : List Schedule) (n : ℕ) (h : rs.length < n) :
    polynomial S rs n = 0 := by
  induction rs generalizing n with
  | nil => simp only [List.length_nil] at h; simp [polynomial,single,h.ne']
  | cons R rs ih =>
    simp only [List.length_cons] at h
    rw [polynomial,ih _ (by omega),if_neg (by omega),ih _ (by omega)]
    ring

theorem apply_poly (rs : List Schedule) (f : ℕ → ℚ) (n : ℕ) :
    reduce S f rs n =
      ∑ i ∈ range (rs.length+1), polynomial S rs i * f (n+i) := by
  induction rs generalizing n with
  | nil => simp [reduce,polynomial,single]
  | cons R rs ih =>
    rw [reduce_cons,ih,ih,List.length_cons]
    simp only [polynomial,add_mul,sum_add_distrib,ite_mul,zero_mul]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [degree S rs (rs.length+1) (by omega),mul_zero,zero_mul,add_zero]
      simp only [mul_sum,mul_assoc]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,show n+1+i=n+(i+1) by omega]

#print axioms apply_poly
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
