import Alias29Settled

/- Scale the checked direct and mean charges, in micro-G.
   This is the budget calculation of the fixed-lane proof, conditional on
   the new replay law and the repair inequalities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
noncomputable section
set_option maxHeartbeats 1000000
def scale : ℚ := 4379 / 4002
def direct : ℚ := scale * (tableCost (quoteOwners candidatePlan) * 10^6)
def mean : ℚ := scale * (tableCost (quoteFirst candidatePlan) * 10^6)
theorem direct_scaled : direct ≤ 1451625629 / 10^5 := by
  have h := ordinaryDirect
  unfold direct scale
  linarith only [h]
theorem mean_scaled : mean ≤ 3107874138 / 10^5 := by
  have h := ordinaryMean
  unfold mean scale
  linarith only [h]

def pad : ℚ := 99998 / 10^10
def dust : ℚ := scale * (2 / 10^10)
def pool (p l d v tail : ℚ) := direct + p + l + scale + d + v + tail + dust + pad
def fits (p l d v tail spare : ℚ) :=
  pool p l d v tail + spare ≤ 22400 ∧
  mean+p+l ≤ 40000 ∧ d+v+tail+dust+pad ≤ 3200

theorem rounds :
    scale = 151 / 138 ∧ scale*2293 ≤ 2510 ∧ scale*2823 ≤ 3089 ∧
    scale*1038 ≤ 1136 ∧ scale*78 ≤ 86 ∧ scale*92 ≤ 101 ∧
    scale*2473 ≤ 2706 ∧ scale*3086 ≤ 3377 ∧ scale*1132 ≤ 1239 ∧
    scale*168 ≤ 184 ∧ scale*3318 ≤ 3631 := by decide +kernel

theorem plan : fits 2510 3089 1136 86 101 (96064949/10^5) := by
  unfold fits pool dust pad scale
  exact ⟨by linarith only [direct_scaled], by linarith only [mean_scaled], by norm_num⟩

theorem minimal : fits 2706 3631 1239 86 184 (3664949/10^5) := by
  unfold fits pool dust pad scale
  exact ⟨by linarith only [direct_scaled], by linarith only [mean_scaled], by norm_num⟩

theorem twoChanges : fits 2706 3377 1239 86 184 (29064949/10^5) := by
  unfold fits pool dust pad scale
  exact ⟨by linarith only [direct_scaled], by linarith only [mean_scaled], by norm_num⟩

/-- Additional charges may be distributed arbitrarily between the four components. -/
theorem extra {a b c e : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : a+b+c+e ≤ 6821/10) :
    fits (2510+a) (3089+b) (1136+c) (86+e) 101 (27854949/10^5) := by
  unfold fits pool dust pad scale
  refine ⟨?_,?_,?_⟩
  · linarith only [h,direct_scaled]
  · linarith only [h,hc,he,mean_scaled]
  · linarith only [h,ha,hb]
#print axioms plan
#print axioms minimal
#print axioms extra
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
