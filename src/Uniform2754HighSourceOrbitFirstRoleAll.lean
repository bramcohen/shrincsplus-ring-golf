import Uniform2754HighSourceOrbitFirstRoleWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3900
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B : ℕ}

def service (B : ℕ) : Probe → Prop
  | .last _ => True
  | .later t _ => B≤t
  | _ => False

theorem byProbe {q : Probe} (h : B≤44) (need : service B q) (hit : probe k B r x q) :
    visible B (Event.path k r) (Event.path k x) := by
  cases q with
  | early | cover => exact False.elim need
  | last i => exact atEnd h (g:=Event.last x) (f:=Event.last r) (i:=i) hit
  | later t ys =>
    obtain ⟨lo,hi,len,m⟩ := hit
    by_cases e : Pair ((Event.path k x).site t) (Sibling (Event.path k r) t)
    · exact primary lo (by omega) e
    have miss : (Event.path k x).site (t+1)≠Sibling (Event.path k r) t := by
      intro eq
      rw [Path.follows] at eq
      exact e (eq ▸ pairStep _ _)
    have p : Geometry.reaches ((Event.path k r).site B).val (t-B)
        ((Event.path k r).site t).val := by
      let w := Event.path k r
      simpa only [Nat.add_sub_of_le lo] using tapeReach w.site w.dir w.follows B (t-B)
    have a : branchHit (unitTape (Event.path k x)) () ys (t+1) (Sibling (Event.path k r) t) := by
      refine m.resolve_left ?_
      rintro (⟨_,u⟩|⟨_,u,_⟩)
      · exact miss u
      change step ((Event.path k x).site t) (!((Event.path k x).dir t))=Sibling _ _ at u
      exact e (u ▸ pairStep _ _)
    exact along ys (by omega) (by omega) (next lo p) miss a

def allowed (B : ℕ) (v : Role) :=
    B+v.lag≤45 ∧ B+v.lag+v.bits.length=46 ∧
    ((v.lag=0 ∧ v.offset=0) ∨ (1024≤v.offset ∧ v.offset≤1024+size v.lag))

theorem read (h : B≤44) (e : visible B (Event.path k r) (Event.path k x)) :
    ∃ v, allowed B v ∧ visit k B ⟨(Event.path k r).site B,false⟩ v x := by
  rcases e with center|⟨u,l,g,z,⟨w,w0,ws,c⟩,aliasHit⟩
  · obtain ⟨len,ok⟩ := readBitsOk x B (46-B)
    refine ⟨⟨0,0,readBits x B (46-B)⟩,⟨by dsimp;omega,by dsimp;omega,Or.inl ⟨rfl,rfl⟩⟩,?_,ok⟩
    change (FrameOf.mk _ false).atSite 0 ((Event.path k x).site B) 0
    rw [center]
    exact FrameOf.zeroSite _
  have cond : ∃ y : ℤ,1024≤y ∧ y≤1024+size (u-B) ∧
      (FrameOf.mk ((Event.path k r).site B) false).atSite (u-B) ((Event.path k x).site u) y := by
    rcases aliasHit with q|q <;> simp only [FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false] at c q ⊢
    · exact ⟨1024+w,by omega,by omega,by omega⟩
    exact ⟨1025+w,by omega,by omega,by omega⟩
  obtain ⟨y,ll,hh,d⟩ := cond
  obtain ⟨len,ok⟩ := readBitsOk x u (46-u)
  refine ⟨⟨u-B,y,readBits x u (46-u)⟩,⟨by dsimp;omega,by dsimp;omega,Or.inr ⟨ll,hh⟩⟩,?_⟩
  unfold visit
  dsimp only
  rw [Nat.add_sub_of_le l]
  exact ⟨d,ok⟩
#print axioms byProbe
#print axioms read
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
