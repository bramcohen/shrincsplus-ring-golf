import Uniform2752LargeFirstReadEdgeRateDirect
import Uniform2752LargeFirstReadEdgeRateArrays
import Uniform2752RetainedPrefixCredit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

def shortHead (v : Interval) : Interval := {v with finish := v.start}

def headRate (v : Interval) (a : ℚ) :=
  if v.continued then 0 else a / Retained.Prefix.scale v

theorem headRate_nn (v : Interval) {a : ℚ} (ha : 0 ≤ a) : 0 ≤ headRate v a := by
  unfold headRate
  split
  · exact le_rfl
  exact div_nonneg ha (Retained.Prefix.scale_pos v).le

theorem first_scale (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) :
    firstEdge w j v i x = (if v.continued then 0 else
      firstEdge w j (shortHead v) i x / 2^(v.finish-v.start)) := by
  simp only [firstEdge,pointEdge,shortHead,Nat.sub_self,pow_zero,div_one,leg]
  split <;> rfl

theorem scale_sum {I : Type} (v : Interval) (S : Finset I) (p f : I → ℚ) (a b : ℚ)
    (eq : ∀ i, p i = if v.continued then 0 else f i / 2^(v.finish-v.start))
    (cap : ∑ i ∈ S, f i ≤ a * (b / 2048)) :
    ∑ i ∈ S, p i ≤ a * headRate v b := by
  simp only [eq,headRate]
  split
  · simp
  rw [← sum_div,Retained.Prefix.scale,show a * (b / (2048 * 2^(v.finish-v.start))) =
    a * (b / 2048) / 2^(v.finish-v.start) by ring]
  exact div_le_div_of_nonneg_right cap (by positivity)

#print axioms first_scale
#print axioms scale_sum
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
