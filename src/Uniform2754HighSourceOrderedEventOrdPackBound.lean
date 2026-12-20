import Uniform2754HighSourceOrderedEventOrdPackInterval
import Uniform2754HighSourceOrderedEventOrdPackFraction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

def envelope (q scale : ℕ) (a : ℚ) :=
  max ((q:ℚ) / scale * a) (((q:ℚ)+1) / scale * a)

theorem envelope_ge (x d scale : ℕ) (hd : 0 < d) (hs : 0 < scale) (a : ℚ) :
    (x:ℚ)/d*a ≤ envelope (x*scale/d) scale a := by
  obtain ⟨lo,hi⟩ := bracket x d scale hd hs
  rcases le_total a 0 with h|h
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right lo h)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_right hi h)

theorem denominator_eq (b : Fin 11) (m n : ℕ) :
    (denominator b.val m n : ℚ) = (Paths.radix b.val : ℚ) * (den b : ℚ)^(m+n) := by
  simp only [denominator,den,WordIndex,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  rfl

theorem denominator_pos (b m n : ℕ) : 0 < denominator b m n := by
  have hb : 0 < _root_.Alias29.FastRows.radix b := (Paths.limits b).1
  unfold denominator
  positivity

#print axioms envelope_ge
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
