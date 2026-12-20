import Uniform2754HighSourceOrderedEventOrdWordResult
import Uniform2754HighSourceOrderedEventOrdCoreOrient
import Uniform2754HighSourceOrderedEventOrdCoreHorizon
import Uniform2754HighSourceOrderedEventOrdCapRowW16q1
import Uniform2754HighSourceOrderedEventOrdCapRowF16q1
import Uniform2754HighSourceOrderedEventOrdCapRowW64q1
import Uniform2754HighSourceOrderedEventOrdCapRowF64q1
import Uniform2754HighSourceOrderedEventOrdCapRowW16q29
import Uniform2754HighSourceOrderedEventOrdCapRowF16q29
import Uniform2754HighSourceOrderedEventOrdCapRowW64q29
import Uniform2754HighSourceOrderedEventOrdCapRowF64q29

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P


include hp in
theorem core_cap_of_late (hl : woLate2 Q r F R A B 46 ≤ 1/4) :
    GC Q r F R A B 46 0 ∅ ≤ 13/10 := by
  have h0 : R 0 = ∅ := by simp [fullRoots]
  have hr : ∀ t, R (t+1) ⊆ {rt path w t} := by
    intro t
    unfold fullRoots
    split
    · simp
    · exact empty_subset _
  have hc : ∀ t, (R t).card ≤ ccf t := by
    intro t
    unfold fullRoots ccf
    split <;> simp
  rw [show (1:ℚ)/4 = 3/10-1/20 by norm_num] at hl
  cases large <;> cases wide <;> cases z
  · exact row2cap_W16q1 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_F16q1 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_W64q1 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_F64q1 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_W16q29 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_F16q29 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_W64q29 path w hp R h0 hr hc 46 le_rfl hl
  · exact row2cap_F64q29 path w hp R h0 hr hc 46 le_rfl hl

include hp in
theorem core_of_oriented
    (hl : ∀ v : ℕ → Bool, v 9 = true →
      woLate2 Q r F (fullRoots (Reflect.path v) v) A B 46 ≤ 1/4)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  have ha : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hb : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  apply (core_horizon (rateOK large wide z) ha hb hs hn 0 ∅).trans
  apply Reflect.oriented path w hp
  intro v hv
  exact core_cap_of_late large wide z v _ (Reflect.path_step v) (hl v hv)

#print axioms core_of_oriented
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
