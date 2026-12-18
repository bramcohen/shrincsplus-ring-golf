import Uniform2754ImagesFeedRoot
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 960000
set_option maxRecDepth 6800
variable (w : Width) (p : Place) (x : Bases) (h : Draw)
private theorem validTree {s u : Shp} {D : Cell → Prop} (eq : s = u)
    (a : Reader Cell Ans (Indexed s) D)
    (g : Goodn merkleNodeOf rsd u ((retarget eq a).get h).1) :
    Goodn merkleNodeOf rsd s (a.get h).1 := by
  subst u
  exact g

theorem countOffers (e : ¬exception w p x h) :
    (directOffers w p x (packets h)).length = 722181 := by
  have eq := (sizes w).2
  have u : Goodn merkleNodeOf rsd (shape w) (tape w p x h).1 :=
    Classical.byContradiction fun bad => e (.inl bad)
  have g := validTree h (whole_eq w) (sampleAll w p x) u
  have c := Goodn.len _ _ g
  simp only [sampleAll,branch_eq,whole] at c
  erw [pairInputs (s:=tree w (levels w)) 7 722181] at c
  rw [listsEqual w p x h e _ 0 _ _ (by omega),listsEqual w p x h e _ 1 _ _ (by omega)] at c
  exact c
#print axioms countOffers
end
end Uniform2754.Calls.Wire.Opening
