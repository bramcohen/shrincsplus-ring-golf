import Uniform2754ImagesOwnerOpen
import Uniform2754CallsDirect
import Uniform2754CallsPrice
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
theorem tight {m : ℕ} (a : Column m 7) (e : ¬clash a) : intact a :=
  fun d => Classical.byContradiction fun bad => e ⟨d,bad⟩
variable (w : Width)
theorem sideSound (a : Side w) (z : Answers) (u : ¬sideBad w a)
    (g : Goodn merkleNodeOf rsd (halfShape w) (tips w a.1))
    (n : (vls merkleNodeOf rsd (halfShape w) (sideTape w (a,z))).Nodup) : valid a := by
  rw [half_values w a z g] at n
  change Goodn merkleNodeOf rsd (.join 0 (HSize w) (.tip 5) (.tip 5)) (tips w a.1) at g
  erw [Goodn] at g
  exact ⟨⟨tight _ (fun h => u (.inl (.inl h))),injective_of_clean (v:=a.1.1 0) g.2.1⟩,
         ⟨tight _ (fun h => u (.inl (.inr h))),injective_of_clean (v:=a.1.2 0) g.2.2.1⟩,
         tight _ (fun h => u (.inr h)),injective_of_clean n⟩

theorem bothSound (a : Bundle w) (z : Pads) (u : ¬bundleBad w a)
    (g : Goodn merkleNodeOf rsd (privateShape w) (ownerTape w (a,z)).1) :
    valid a.1.1 ∧ valid a.1.2 := by
  change Goodn merkleNodeOf rsd (.join 0 (rootCount w) (halfShape w) (halfShape w))
    (subTape w (a.1,z.1)) at g
  erw [Goodn] at g
  exact ⟨sideSound w _ z.1.1 (fun h => u (.inl h)) g.1.1 g.2.1,
    sideSound w _ z.1.2 (fun h => u (.inr h)) g.1.2 g.2.2.1⟩
#print axioms bothSound
end
end Uniform2754.Calls.Wire.Opening
