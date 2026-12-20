import Uniform2754HighSourceOrderedEventOrdForestMomentSuffix
import Uniform2754HighSourceOrderedEventOrdForestTerminal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

variable {N : ℕ} {d : Schedule} {C : ℝ}
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param

def capacity (d : Schedule) (C : ℝ) (Y : Family N) :=
  C * (extend d).mass (readDay Y) 36 9 ∅

include hp in
theorem combined (a : Data h path d) (hn : N ≤ 46) (h0 : 0 ≤ C) (hc : C ≤ 6)
    (W : Family N → Family N → ℝ)
    (hrow : ∀ Y ∈ middle R N 36, jointCharge h path Y ≤ ∑ Z ∈ middle R N 36, W Y Z)
    (hcol : ∀ Z ∈ middle R N 36, ∑ Y ∈ middle R N 36, W Y Z ≤ capacity d C Z) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  apply late_le h path hp hn
  have zero : ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun he => (mem_filter.mp hy).2 (fun i hi => he i (by omega))
  have eq : ∑ Y ∈ RunChain.late R N, jointCharge h path Y =
      (∑ Y ∈ middle R N 36, jointCharge h path Y) +
      ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y :=
    (sum_filter_add_sum_filter_not _ (TailEmpty (10+36)) _).symm
  rw [eq,zero,add_zero]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hcol).trans ?_
  unfold capacity
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (a.mass hp R N) h0).trans ?_
  linarith

#print axioms combined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
