import Uniform2754HighSourceOrderedEventOrdIntegerSign
import Uniform2754HighSourceOrderedEventOrdIntegerMultiplier

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable (p : Phase) (q m c : ℕ)

def exponent := if 16 ≤ c then 0 else
  match p with
  | none => 0
  | some d => freeSlots p q m c * d.val

def priceDen (D : ℕ) := 2045^(exponent p q m c) * D^4

def priceSides (D : ℕ) (f : Fin 4 → ℕ) (S : Res) : Sides (priceDen p q m c D) :=
  signed _ ((2046:ℤ)^(exponent p q m c) *
    ∏ d, coeffInt f D (if 16 ≤ c then none else p) S d)

theorem priceSides_eq {D : ℕ} (h : 0 < D) (f : Fin 4 → ℕ) (S : Res) :
    (priceSides p q m c D f S).value = factor p (ratio f D) q m c S := by
  rw [priceSides,signed_eq,priceDen,factor]
  by_cases hc : 16 ≤ c
  · simp only [exponent,if_pos hc,pow_zero,one_mul,multiplier_eq f h,Nat.cast_pow]
  simp only [if_neg hc,multiplier_eq f h,exponent,Plan.factor]
  cases p <;> simp [div_pow,div_mul_div_comm]

#print axioms priceSides_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
