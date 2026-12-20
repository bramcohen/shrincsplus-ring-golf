import Uniform2754HighSourceOrderedEventOrdCoreHorizon
import Uniform2754HighSourceOrderedEventOrdForestNormal
import Uniform2754HighSourceOrderedEventOrdCapRowF16q29

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param

include hp in
theorem core_cap_of_late (hl : woLate2 Q r F R A B 46 ≤ 1/4)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  apply (core_horizon rateOK hA hB hs hn 0 ∅).trans
  refine row2cap_F16q29 path b hp R ?_ ?_ ?_ 46 le_rfl ?_
  · simp [fullRoots]
  · intro t
    unfold fullRoots
    split
    · simp
    · exact empty_subset _
  · intro t
    unfold fullRoots ccf
    split <;> simp
  · rw [show (3:ℚ)/10-1/20 = 1/4 by norm_num]
    exact hl

#print axioms core_cap_of_late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
