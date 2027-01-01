import Uniform2752InteriorParamComplete
import Uniform2752InteriorParamSource
import Uniform2752InteriorParamJoint

/-! The physical family and the unrounded budget, with no tariff checks left to supply. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Paths Batch Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
noncomputable section

theorem completeAtLoad (q : ℕ) : CompleteAt q :=
  fun _ _ => Sieve.Later.TariffKeys.completeEverywhere _ _ _

def physicalSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ) :=
  tapeSource k lo hi (completeAtLoad q) place menu

theorem integrated {f : Kernel}
    (data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
        ∀ c ∈ cases selected k q, Nonempty (SourceCheck (physicalSource k q lo hi place menu) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine unroundedJoint ?_ price
  intro k i lo
  obtain ⟨place,menu,cert⟩ := data k (i.val+1) lo i.isLt
  exact ⟨physicalSource k _ lo i.isLt place menu,cert⟩

#print axioms completeAtLoad
#print axioms integrated
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
