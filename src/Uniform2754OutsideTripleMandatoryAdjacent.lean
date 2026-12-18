import Uniform2754OutsideTripleMandatoryReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {H : Type} {p : Tapes H} {f : FrameOf} {w : Path} {t : ℕ}

private theorem cross {x y : Site} (u : f.atSite 1 x 1027) (v : f.atSite 1 y 3) :
    x ≠ y ∧ step x (f.turnBit true) = step y (f.turnBit false) := by
  constructor
  · rintro rfl
    unfold FrameOf.atSite Geometry.same at u v
    omega
  apply Fin.ext
  cases r : f.reverse <;>
    simp [FrameOf.atSite,orient,FrameOf.turnBit,r,step,Geometry.same] at u v ⊢ <;> omega

/-- If an adjacent immediate repair does not coincide with an ordinary
activation, the remaining helper's site and direction are both prescribed. -/
theorem immediate (anchor : f.atSite 0 (w.site t) 1) (turn : w.dir t = f.turnBit true)
    (miss : ¬Visited p (t+1) (Sibling w t)) (pay : Immediate p w t) :
    ∃ h, f.atSite 1 (p.pos h (t+1)) 1027 ∧
      (Used p w (t+1) h ∨
        (p.dir h (t+1) = f.turnBit false ∧ w.dir (t+1) = f.turnBit false)) := by
  have s : f.atSite 1 (Sibling w t) 2 := by
    rw [Sibling, turn,show (!f.turnBit true)=f.turnBit false by cases r:f.reverse <;>
      simp [FrameOf.turnBit,r]]
    exact f.stepSite anchor false
  have v : f.atSite 1 (w.site (t+1)) 3 := by
    rw [w.follows,turn]; exact f.stepSite anchor true
  obtain ⟨h,m⟩ := pay (f.turnBit true)
  have n : p.pos h (t+1) ≠ Sibling w t := fun e => miss ⟨h,e⟩
  have u : f.atSite 1 (p.pos h (t+1)) 1027 := by
    rcases m with m|m
    · exact f.otherSite s true false n m.symm
    exact f.otherSite s true true n m.symm
  refine ⟨h,u,?_⟩
  obtain ⟨ne,e⟩ := cross u v
  have casesTurn (b : Bool) : b=f.turnBit false ∨ b=f.turnBit true := by
    cases b <;> cases r : f.reverse <;> simp [FrameOf.turnBit,r]
  rcases casesTurn (p.dir h (t+1)) with a|a
  · rcases casesTurn (w.dir (t+1)) with b|b
    · exact Or.inr ⟨a,b⟩
    refine Or.inl ⟨ne,Or.inr (Or.inr ?_)⟩
    rw [a,b]
    simpa [FrameOf.turnBit] using (show step (p.pos h (t+1)) (!(f.turnBit false)) =
        step (w.site (t+1)) (!(f.turnBit true)) by
      cases r : f.reverse <;> simp [FrameOf.turnBit,r] at e ⊢ <;> exact e)
  refine Or.inl ⟨ne,?_⟩
  rw [p.follows,a,e]
  cases f.turnBit false <;> simp

#print axioms immediate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
