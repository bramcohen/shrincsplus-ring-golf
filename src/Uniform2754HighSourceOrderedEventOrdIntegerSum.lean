import Uniform2754HighSourceOrderedEventOrdIntegerInput

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
variable (A : Res → Input) (m : ℕ)

def charges (g : Input → ℕ → ℕ) :=
  ∑ S, Packed.extract m 16 (A S).x (g (A S)) (A S).tail (A S).base

theorem sum_eq (X Y Z : ℕ)
    (hx : ∀ S, (A S).dx = X) (hy : ∀ S, (A S).dy = Y) (hz : ∀ S, (A S).dz = Z) :
    (∑ S, (A S).price m 16) =
      ((charges A m Input.plus : ℚ) - charges A m Input.minus) / ((X*Y*Z:ℕ):ℚ) := by
  simp only [Input.price,hx,hy,hz,charges,Nat.cast_sum,Nat.cast_mul]
  rw [←Finset.sum_div,Finset.sum_sub_distrib]

theorem booked (X Y Z T U : ℕ) (h : 0 < X*Y*Z) (ht : 0 < T)
    (hx : ∀ S, (A S).dx = X) (hy : ∀ S, (A S).dy = Y) (hz : ∀ S, (A S).dz = Z)
    (he : charges A m Input.plus * T ≤ U * (X*Y*Z) + charges A m Input.minus * T) :
    (∑ S, (A S).price m 16) ≤ (U:ℚ)/T := by
  rw [sum_eq A m X Y Z hx hy hz,div_le_div_iff₀ (by exact_mod_cast h : (0:ℚ) < (↑(X*Y*Z:ℕ):ℚ))
    (by positivity : (0:ℚ) < T),sub_mul,sub_le_iff_le_add]
  exact_mod_cast he

#print axioms booked
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
