import Uniform2754HighSourceOrderedEventOrdWordShared
import Uniform2754HighSourceOrderedEventOrdWordCapRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P


/-- Only shared bundles on oriented paths need a further numerical bound. -/
def SharedTarget : Prop :=
  ∀ (large wide z : Bool) (v : ℕ → Bool), v 9 = true →
    sharedCost large wide z v (Reflect.path v) 46 ≤ 1987/10000

/-- Alternatively one may bound the full late sum, including singleton legs. -/
def JointTarget : Prop :=
  ∀ (large wide z : Bool) (v : ℕ → Bool), v 9 = true →
    ∑ Y ∈ RunChain.late (fullRoots (Reflect.path v) v) 46,
      jointCharge large wide z v (Reflect.path v) Y ≤ 5/21

variable {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ fullRoots path w t) {n : ℕ} (hn : n ≤ 46)
include hp hs hn

theorem core_of_shared (target : SharedTarget) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  refine core_of_oriented large wide z w path hp ?_ hs hn
  intro v hv
  exact late_of_shared large wide z v (Reflect.path v) (Reflect.path_step v) hv le_rfl
      (target large wide z v hv)

theorem core_of_joint (target : JointTarget) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  refine core_of_oriented large wide z w path hp ?_ hs hn
  intro v hv
  exact late_le large wide z v (Reflect.path v) (Reflect.path_step v) le_rfl
      (target large wide z v hv)

#print axioms core_of_shared
#print axioms core_of_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
