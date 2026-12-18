import Uniform2754HighSourceShadow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x y : Ticket)
theorem sentDifferent (t : ℕ) (sent : Sibling (Event.path k y) t=Sibling (Event.path k x) t)
    (apart : (Event.path k y).site t≠(Event.path k x).site t) :
    (Event.path k y).site (t+1) ≠ (Event.path k x).site (t+1) := by
  intro e
  rw [Path.follows,Path.follows] at e
  have g : Pair ((Event.path k y).site t)
      (step ((Event.path k x).site t) ((Event.path k x).dir t)) := by
    rw [←e]
    exact pairStep _ _
  apply apart
  apply pairParent g
  unfold Sibling at sent
  rw [←sent]
  exact pairStep _ _

theorem afterSend (t d : ℕ) (lt : t<d) (word : t/4=d/4)
    (sent : Sibling (Event.path k y) t=Sibling (Event.path k x) t)
    (apart : (Event.path k y).site t≠(Event.path k x).site t) :
    Sibling (Event.path k y) d≠Sibling (Event.path k x) d := by
  intro e
  obtain ⟨v,l,u,q⟩ := sendGap k x y t sent
  have nz : v≠0 := by
    intro a
    apply sentDifferent k x y t sent apart
    apply Fin.ext
    unfold Geometry.same at q
    omega
  let n := d-(t+1)
  have g := physicalGap (Event.tapes k (fun _ : Unit => y)) (Event.path k x) (t+1) n () q
  rw [show t+1+n=d by unfold n;omega] at g
  obtain ⟨w,z⟩ := noInsideWord g l u (show n≤3 by unfold n;omega) nz
  simp only [Event.tapes] at w z
  have ne : ¬Geometry.same ((Event.path k y).site d).val ((Event.path k x).site d).val := by
    intro r
    apply w
    unfold Geometry.same at *
    omega
  rcases aliasOnly (bitNat _) (bitNat _) ne (eqChild _ _ _ _ e) with a|a
  · apply z
    refine ⟨0,by decide,by decide,?_⟩
    unfold Geometry.same at a ⊢
    omega
  apply z
  refine ⟨1,by decide,by decide,?_⟩
  unfold Geometry.same at a ⊢
  omega
#print axioms afterSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
