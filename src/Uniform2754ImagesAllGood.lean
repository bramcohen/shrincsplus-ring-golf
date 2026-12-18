import Uniform2754ImagesClimb
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
private theorem back {s u : Shp} {D : Cell → Prop} (eq : s = u)
    (a : Reader Cell Ans (Indexed s) D) (h : Draw)
    (g : Goodn merkleNodeOf rsd u ((retarget eq a).get h).1) :
    Goodn merkleNodeOf rsd s (a.get h).1 := by
  subst u
  exact g

variable (w : Width) (p : Place) (x : Bases) (h : Draw) (o : Fin 64)
theorem allGood (b : o.val < w.owners) (e : ¬exception w p x h) :
    atLeaf w p x h o := by
  have u : Goodn merkleNodeOf rsd (shape w) (tape w p x h).1 :=
    Classical.byContradiction fun bad => e (.inl bad)
  have g := back (whole_eq w) (sampleAll w p x) h u
  simp only [sampleAll,branch_eq,whole,Goodn] at g
  have k := (sizes w).2
  have l := width_le w
  by_cases a : o.val < 2^(levels w).length
  · exact fromClimb w p x h _ 0 (sizes w).1 (by omega) o g.1.1 (by simp) (by simpa using a)
  · exact fromClimb w p x h _ 1 (sizes w).1 (by omega) o g.1.2 (by simpa using Nat.le_of_not_gt a) (by omega)

theorem applies (b : o.val < w.owners) (e : ¬exception w p x h) :
    let a := (raw p w o (x o).1 (x o).2).get h
    valid a.1.1 ∧ valid a.1.2 := by
  have g := allGood w p x h o b e
  unfold atLeaf at g
  rw [leaf_eq] at g
  exact bothSound w _ _ (fun t => e (.inr ⟨⟨o.val,b⟩,t⟩)) g
#print axioms applies
end
end Uniform2754.Calls.Wire.Opening
