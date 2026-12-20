import Uniform2754HighSourceOrderedEventOrdCorePartition
import Uniform2754HighSourceOrderedEventOrdPinSharedBudget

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

/-- One scalar check for each of the two bit sequences. -/
def sharedTarget (hill : Bool) : Prop :=
  sharedCost hill (reference hill) 46 ≤ 1987/10000

include hp in
theorem core_of_shared (hc : sharedTarget h)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 :=
  core_reference h path hp
    (late_of_shared h (reference h) (reference_step h) (le_refl 46) hc) hs hn

#print axioms core_of_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
