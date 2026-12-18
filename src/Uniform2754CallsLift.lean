import Uniform2754CallsAlign

/-! Lift agreement through the whole search, including the offer reader. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2800
set_option exponentiation.threshold 600

variable (w : Width) (p : Place) (x : Bases) {h g : Draw} (e : packets h = packets g)
include e

theorem same_channel (c : Channel) :
    (channel p c).get h = (channel p c).get g := by
  funext i
  exact congrFun e ⟨upper p c i.1.toFin i.2.toFin,upper_bound ..⟩

theorem same_leaf (o : Fin 64) (l r : Base) :
    Aligned (privateShape w) ((leaf p w o l r).get h) ((leaf p w o l r).get g) := by
  rw [leaf_eq,leaf_eq,show h ∘ physical = g ∘ physical from e]
  exact aligned_owner w _ _ _

theorem same_climb (xs : RowsSpec) (j : ℕ) (ht : xs.length ≤ 5)
    (hj : (j+1)*2^xs.length ≤ 64) :
    Aligned (tree w xs) ((climb w p x xs j ht hj).get h) ((climb w p x xs j ht hj).get g) := by
  induction xs generalizing j with
  | nil =>
    rw [climb]
    exact same_leaf w p e _ _ _
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [climb,Reader.expand,branch_eq]
    refine merge b n (ih _ _ _) (ih _ _ _) ?_
    exact fun _ i _ => congrFun (same_channel p e _) i

theorem same_all :
    Aligned (whole w) ((sampleAll w p x).get h) ((sampleAll w p x).get g) ∧
      ((sampleAll w p x).get h).2 = ((sampleAll w p x).get g).2 := by
  simp only [sampleAll,branch_eq]
  exact ⟨merge 7 722181 (same_climb w p x e _ _ _ _) (same_climb w p x e _ _ _ _)
    (fun _ i _ => congrFun (same_channel p e _) i),same_channel p e _⟩

omit e in
private theorem move {s u : Shp} {D : Cell → Prop} (eq : s = u)
    (a : Reader Cell Alias29.Shortage.Ans (Indexed s) D)
    (hs : Aligned s (a.get h) (a.get g) ∧ (a.get h).2 = (a.get g).2) :
    Aligned u ((retarget eq a).get h) ((retarget eq a).get g) ∧
      ((retarget eq a).get h).2 = ((retarget eq a).get g).2 := by
  subst u
  exact hs

theorem same_tape :
    Aligned (shape w) (tape w p x h) (tape w p x g) ∧
      (tape w p x h).2 = (tape w p x g).2 :=
  move (whole_eq w) (sampleAll w p x) (same_all w p x e)

#print axioms same_tape
end
end Uniform2754.Calls.Wire
