import Uniform2754HighSourceSwap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {f : FrameOf} {j : ℕ} {u v : Site}

theorem meetEdge (p : f.atSite j u (1024+size j)) (q : f.atSite j v (size j)) :
    step u (f.turnBit true) = step v (f.turnBit false) := by
  have a := f.stepSite p true
  have b := f.stepSite q false
  apply samePoint _ b
  unfold FrameOf.atSite Geometry.same at a ⊢
  simp at a ⊢
  omega

theorem flipIn (f : FrameOf) : (!(f.turnBit true))=f.turnBit false := by
  unfold FrameOf.turnBit
  cases f.reverse <;> rfl
theorem invertBit (f : FrameOf) {b : Bool} (ne : b≠f.turnBit false) :
    b=f.turnBit true := by
  unfold FrameOf.turnBit at *
  cases a : f.reverse <;> cases b <;> simp_all

variable {t : Fin 46} {cut : ℕ} {a y z : Ticket}
theorem seamVisit (p : f.atSite j u (1024+size j)) (q : f.atSite j v (size j))
    (e : bridge t cut (f.turnBit false) a y z) (inward : Event.turn a t.val≠f.turnBit false) :
    step u (Event.turn a t.val) = step v (Event.turn y t.val) ∧ holds t cut y a := by
  obtain ⟨_,b,w⟩ := e
  rw [if_neg inward] at w
  rw [b,invertBit f inward,flipIn]
  exact ⟨meetEdge p q,w⟩

theorem seamSend (p : f.atSite j u (1024+size j)) (q : f.atSite j v (size j))
    (e : bridge t cut (f.turnBit false) a y z) (outward : Event.turn a t.val=f.turnBit false) :
    step u (!(Event.turn a t.val)) = step v (!(Event.turn y t.val)) ∧ holds t cut z a ∧
      (∀ d, d/4<cut → Event.digits y d=Event.digits a d) := by
  have w := e.2.2
  rw [if_pos outward] at w
  have r : (!(f.turnBit false))=f.turnBit true := by rw [←flipIn,Bool.not_not]
  rw [e.2.1,outward,r,flipIn]
  exact ⟨meetEdge p q,w,keepDigit t cut _ e⟩
#print axioms seamVisit
#print axioms seamSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
