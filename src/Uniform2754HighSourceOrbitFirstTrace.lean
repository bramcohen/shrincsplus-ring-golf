import Uniform2754HighSourceOrbitFirstAffine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix

def turns (x : Ticket) (c : ℕ) : List Bool → Prop
  | [] => True
  | b::bs => Event.turn x c=b ∧ turns x (c+1) bs

theorem readWord (k : Fin 3) (H : Ticket → Prop) (x : Ticket) (s : Site) (c : ℕ)
    (bs : List Bool) : word k H c s bs x ↔
      H x ∧ (Event.path k x).site c=s ∧ turns x c bs := by
  induction bs generalizing H c s with
  | nil => simp [word,turns]
  | cons b bs ih =>
    rw [word,ih,turns]
    refine ⟨fun e => ⟨e.1.1,e.1.2.1,e.1.2.2,e.2.2⟩,?_⟩
    rintro ⟨h,v,u,w⟩
    refine ⟨⟨h,v,u⟩,?_,w⟩
    rw [(Event.path k x).follows,v]
    exact congrArg (step s) u

structure Role where
  lag : ℕ
  offset : ℤ
  bits : List Bool

def visit (k : Fin 3) (B : ℕ) (face : FrameOf) (v : Role) (x : Ticket) : Prop :=
  face.atSite v.lag ((Event.path k x).site (B+v.lag)) v.offset ∧ turns x (B+v.lag) v.bits

theorem readVisit (k : Fin 3) (H : Ticket → Prop) (B : ℕ) (v : Role)
    (r : Bool) (y : Site) (x : Ticket) :
    word k H (B+v.lag) (landing r v.lag v.offset y) v.bits x ↔
      H x ∧ visit k B ⟨y,r⟩ v x := by
  rw [readWord,visit,lands]
#print axioms readVisit
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
