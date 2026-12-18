import Uniform2754HighSourceOrbitFirstJoint
import Uniform2754OrdinaryHistoryProbeCenterSuffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2800
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def legal (v : Role) := v.lag≤9 ∧ v.lag+v.bits.length=10 ∧
  ((v.lag=0 ∧ v.offset=0) ∨ (1024≤v.offset ∧ v.offset≤1024+size v.lag))

def readBits (x : Ticket) (m : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => Event.turn x m :: readBits x (m+1) n

theorem readBitsOk (x : Ticket) (m n : ℕ) :
    (readBits x m n).length=n ∧ turns x m (readBits x m n) := by
  induction n generalizing m with
  | zero => simp [readBits,turns]
  | succ n ih => simp [readBits,turns,(ih (m+1)).1,(ih (m+1)).2]

def attends (k : Fin 3) (r x : Ticket) (v : Role) :=
  visit k 36 ⟨(Event.path k r).site 36,false⟩ v x

theorem reportRole {z : Seam.Point} (e : Seam.Seen (Event.path k r) (Event.path k x) z) :
    ∃ v, legal v ∧ attends k r x v := by
  obtain ⟨⟨b,⟨u,l,h,f⟩,c⟩,eq⟩ := e
  have lo := z.1.isLt
  obtain ⟨len,ok⟩ := readBitsOk x (36+z.1.val) (10-z.1.val)
  have a : ∃ y : ℤ,1024≤y ∧ y≤1024+size z.1.val ∧
      (FrameOf.mk ((Event.path k r).site 36) false).atSite z.1.val z.2 y := by
    rcases c with c|c <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false] at c f ⊢
    · exact ⟨1024+u,by omega,by omega,by omega⟩
    exact ⟨1025+u,by omega,by omega,by omega⟩
  obtain ⟨y,ll,hh,d⟩ := a
  refine ⟨⟨z.1.val,y,readBits x (36+z.1.val) (10-z.1.val)⟩,⟨by dsimp;omega,?_,Or.inr ⟨ll,hh⟩⟩,?_,ok⟩
  · dsimp only;omega
  dsimp only
  rw [eq]
  exact d

theorem fromProbe {q : Probe} (need : Seam.required q) (p : probe k 36 r x q) :
    ∃ v, legal v ∧ attends k r x v := by
  by_cases center : (Event.path k x).site 36=(Event.path k r).site 36
  · obtain ⟨l,h⟩ := readBitsOk x 36 10
    refine ⟨⟨0,0,readBits x 36 10⟩,⟨by norm_num,by dsimp;simp [l],Or.inl ⟨rfl,rfl⟩⟩,?_,h⟩
    change (FrameOf.mk _ false).atSite 0 ((Event.path k x).site 36) 0
    rw [center]
    exact FrameOf.zeroSite _
  have hit : Seam.Possible (Event.path k r) (Event.path k x) q := by
    cases q with
    | early | cover => exact False.elim need
    | last i => exact ⟨Event.last x,Event.last r,p⟩
    | later i ys =>
      obtain ⟨lo,hi,len,a⟩ := p
      refine ⟨lo,hi,len,?_⟩
      rcases a with (⟨_,b⟩|⟨_,b,_⟩)|b
      · change (Event.path k x).site (i+1)=Sibling _ _ at b
        rw [(Event.path k x).follows] at b
        exact Or.inl (b ▸ pairStep _ _)
      · change step ((Event.path k x).site i) (!((Event.path k x).dir i))=Sibling _ _ at b
        exact Or.inl (b ▸ pairStep _ _)
      exact Or.inr b
  rcases Seam.triggered center hit with ⟨z,_,e⟩|⟨z,_,e⟩ <;> exact reportRole e
#print axioms fromProbe
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
