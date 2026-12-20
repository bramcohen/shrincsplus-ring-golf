import Uniform2754HighSourceOrderedEventOrdSourceEdges
import Uniform2754HighSourceOrderedEventOrdSourceCatalan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def weight (n z l : ℕ) (x : ℚ) (d : ℕ) :=
  ((overlap n z l - edges n z l : ℕ):ℚ) * x^d + (edges n z l : ℚ) * x^(d+1)

theorem weight_mono (n z l d : ℕ) {x y : ℚ} (hx : 0 ≤ x) (he : x ≤ y) :
    weight n z l x d ≤ weight n z l y d := by
  unfold weight
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx he _) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx he _) (by positivity))

def numerator (n z l c F d : ℕ) :=
  (overlap n z l - edges n z l) * c^d * F + edges n z l * c^(d+1)

theorem weight_eq (n z l c F d : ℕ) (hf : 0 < F) :
    weight n z l ((c:ℚ)/F) d = (numerator n z l c F d : ℚ) / (F:ℚ)^(d+1) := by
  have hp : (F:ℚ) ≠ 0 := by positivity
  simp only [weight,numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,div_pow,pow_succ]
  field_simp

theorem depth_bound (n z l a c F d h : ℕ) (hf : 0 < F) (he : a*F+c^2 ≤ c*F) :
    weight n z l (charge ((a:ℚ)/F) h) d ≤
      (numerator n z l c F d : ℚ) / (F:ℚ)^(d+1) := by
  rw [←weight_eq _ _ _ _ _ _ hf]
  exact weight_mono _ _ _ _ (charge_nn (by positivity) _) (charge_units a c F hf he h)

#print axioms depth_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
