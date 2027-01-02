import Uniform2754ImagesFeedReady
import Uniform2754ImagesFeed
import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6200
private theorem unpackTree {s u : Shp} {D : Cell → Prop} (eq : s = u)
    (a : Reader Cell Ans (Indexed s) D) (h : Draw)
    (g : Goodn merkleNodeOf rsd u ((retarget eq a).get h).1) :
    Goodn merkleNodeOf rsd s (a.get h).1 := by
  subst u
  exact g
variable (w : Width) (p : Place) (x : Bases) (h : Draw)
theorem bothReady (e : ¬exception w p x h) :
    feedReady w p x (packets h) (levels w) 0 ∧ feedReady w p x (packets h) (levels w) 1 := by
  have u : Goodn merkleNodeOf rsd (shape w) (tape w p x h).1 :=
    Classical.byContradiction fun bad => e (.inl bad)
  have g := unpackTree (whole_eq w) (sampleAll w p x) h u
  simp only [sampleAll,branch_eq,whole,Goodn] at g
  have k := (sizes w).2
  have l := width_le w
  exact ⟨readyBranch w p x h e _ 0 (sizes w).1 (by omega) (by omega) g.1.1,
    readyBranch w p x h e _ 1 (sizes w).1 (by omega) (by omega) g.1.2⟩
#print axioms bothReady
end
end Uniform2754.Calls.Wire.Opening
