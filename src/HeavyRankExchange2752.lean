import HeavyMeetingVolume2752
import HeavyColumnFactor2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

namespace Projection
open Paths Reentry GuardPower.Exchange
attribute [local irreducible] Finset.univ
variable {I : Type} {J : Fin 11 → Type} (e : ∀ z, J z ↪ I)

abbrev Slice (J : Fin 11 → Type) := ∀ z, J z → Ranked z

def selectRanks (y : Strip I) : Slice J := fun z j => y z (e z j)

def swap (v : Strip I × Slice J) : Strip I × Slice J :=
  (fun z => put (e z) (v.1 z) (v.2 z), selectRanks e v.1)

theorem swap_twice : Function.Involutive (swap e) := by
  intro v
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · exact congrArg Prod.fst (twice (e z) (v.1 z,v.2 z))
  exact congrArg Prod.snd (twice (e z) (v.1 z,v.2 z))

def changeRanks : Strip I × Slice J ≃ Strip I × Slice J :=
  ⟨swap e,swap e,swap_twice e,swap_twice e⟩

theorem select_swap (v : Strip I × Slice J) :
    selectRanks e ((changeRanks e).symm v).1 = v.2 :=
  funext fun z => funext fun j => placed (e z) (v.1 z) (v.2 z) j

end Projection

#print axioms Projection.swap_twice
#print axioms Projection.select_swap
end Meeting
end
end Uniform2752.Heavy.Middle
