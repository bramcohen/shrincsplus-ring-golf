import Uniform2754HighSourceSeam
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x y : Ticket)

theorem sendGap (d : ℕ) (e : Sibling (Event.path k y) d=Sibling (Event.path k x) d) :
    ∃ v : ℤ, -2≤v ∧ v≤2 ∧ Geometry.same v
      (((Event.path k y).site (d+1)).val - ((Event.path k x).site (d+1)).val : ℤ) := by
  refine ⟨2*((Event.path k y).dir d).toNat-2*((Event.path k x).dir d).toNat,?_⟩
  have f := congrArg Fin.val e
  rw [Path.follows,Path.follows]
  cases a : (Event.path k x).dir d <;> cases b : (Event.path k y).dir d <;>
    simp [Sibling,a,b,step,Geometry.same] at f ⊢ <;> omega

theorem rankClean {i d j : ℕ} {z : ℤ} (prior : d < i+1+j)
    (word : d/4=(i+1+j)/4) (age : j≤1) (left : 0≤z) (right : z≤2)
    (hit : (siblingFrame (Event.path k x) i).atSite j
      ((Event.path k y).site (i+1+j)) (1024+z)) :
    Sibling (Event.path k y) d ≠ Sibling (Event.path k x) d := by
  intro e
  obtain ⟨v,l,u,w⟩ := sendGap k x y d e
  let t := i+1+j-(d+1)
  have a := physicalGap (Event.tapes k (fun _ : Unit => y)) (Event.path k x) (d+1) t () w
  rw [show d+1+t=i+1+j by unfold t;omega] at a
  obtain ⟨m,eq,s,h,_⟩ := gapBound a l u
  have b : size t ≤ 4 := size_mono (show t≤2 by unfold t;omega)
  let X := Event.path k x
  obtain ⟨r,g,c,f⟩ := tapeReach X.site X.dir X.follows (i+1) j
  rw [X.follows i] at f
  unfold siblingFrame FrameOf.atSite Sibling orient at hit
  simp only [X,Event.tapes,Geometry.same,step] at hit eq f
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp age with q|q <;>
    rw [q] at hit eq f c <;>
    cases a : (Event.path k x).dir i <;>
    simp [a,size] at hit f c eq <;> omega
#print axioms rankClean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
