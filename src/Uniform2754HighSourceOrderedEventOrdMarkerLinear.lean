import Uniform2754HighSourceOrderedEventOrdMarkerBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

/-- Track the value and every outcome mass through one nonnegative
linear combination. -/
structure Expansion (w : Mark → ℚ) (v : ℚ) (m : Mark → ℚ) : Prop where
  nn : ∀ a, 0 ≤ m a
  sum : v = ∑ a, m a * w a

namespace Expansion
variable {w m t : Mark → ℚ} {x y c : ℚ}

theorem add (hx : Expansion w x m) (hy : Expansion w y t) :
    Expansion w (x+y) (fun a => m a + t a) := by
  refine ⟨fun a => add_nonneg (hx.nn a) (hy.nn a),?_⟩
  simp only [add_mul,sum_add_distrib,hx.sum,hy.sum]

theorem mul (hx : Expansion w x m) (hc : 0 ≤ c) :
    Expansion w (c*x) (fun a => c*m a) := by
  refine ⟨fun a => mul_nonneg hc (hx.nn a),?_⟩
  simp only [hx.sum,mul_sum,mul_assoc]

theorem half (hx : Expansion w x m) :
    Expansion w (x/2) (fun a => m a / 2) := by
  simpa only [div_eq_inv_mul] using hx.mul (show (0:ℚ) ≤ 2⁻¹ by norm_num)

theorem point (a : Mark) : Expansion w (w a) (fun b => if a = b then 1 else 0) := by
  constructor
  · intro b
    split <;> norm_num
  simp

#print axioms point
end Expansion
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
