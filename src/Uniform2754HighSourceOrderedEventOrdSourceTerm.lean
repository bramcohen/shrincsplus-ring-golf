import Uniform2754HighSourceOrderedEventOrdSourcePolynomial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def term (d k z c F : ℕ) :=
  numerator (2^k) z (2^d+1) c F d * 2^(10-k) * F^(18-(d+1))

def physical (d k z : ℕ) (x : ℚ) :=
  weight (2^k) z (2^d+1) x d / (2:ℚ)^k

theorem term_bound {d k : ℕ} (hd : d < 18) (hk : k ≤ 10)
    (z a c F h : ℕ) (hf : 0 < F) (he : a*F+c^2 ≤ c*F) :
    physical d k z (charge ((a:ℚ)/F) h) ≤ (term d k z c F : ℚ) / (1024*F^18) := by
  unfold physical
  apply le_trans (div_le_div_of_nonneg_right
    (depth_bound _ _ _ _ _ _ _ _ hf he) (by positivity))
  simp only [term,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_of_eq
  rw [div_eq_iff (by positivity)]
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have hf' : (F:ℚ)^(18-(d+1)) * F^(d+1) = (F:ℚ)^18 := by
    rw [←pow_add,Nat.sub_add_cancel hd]
  have hk' : (2:ℚ)^(10-k) * 2^k = 1024 := by
    rw [←pow_add,Nat.sub_add_cancel hk]
    norm_num
  rw [←hf',←hk']
  ring

#print axioms term_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
