import Uniform2754HighSourceOrbitFirstRoleSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3900

section
set_option maxRecDepth 3600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
namespace AnyCut
variable {B u : ℕ} {a w : Path} {s : Site}

def visible (B : ℕ) (w a : Path) : Prop := a.site B=w.site B ∨
  ∃ u, B≤u ∧ u≤45 ∧ ∃ z : Site,Geometry.reaches (w.site B).val (u-B) z.val ∧
    AliasSite (a.site u) z

theorem localHit (l : B≤u) (h : u≤45)
    (e : AliasSite (a.site u) (w.site u)) : visible B w a := by
  refine Or.inr ⟨u,l,h,w.site u,?_,e⟩
  simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows B (u-B)

theorem together (l : B≤u) (h : u≤45)
    (e : a.site u=w.site u) : visible B w a := by
  induction u with
  | zero => exact Or.inl (by rw [show B=0 by omega];exact e)
  | succ u ih =>
    by_cases early : B=u+1
    · exact Or.inl (by rw [early];exact e)
    by_cases same : a.site u=w.site u
    · exact ih (by omega) (by omega) same
    rw [a.follows,w.follows] at e
    exact localHit (by omega) (by omega) (aliasNeeded same e)

theorem primary (l : B≤u) (h : u≤45) {b : Bool}
    (hit : Pair (a.site u) (step (w.site u) b)) : visible B w a := by
  by_cases same : a.site u=w.site u
  · exact together l h same
  apply localHit l h
  rcases hit with e|e <;> exact aliasNeeded same e.symm

theorem next {b : Bool} (l : B≤u) (e : Geometry.reaches (w.site B).val (u-B) s.val) :
    Geometry.reaches (w.site B).val (u+1-B) (step s b).val := by
  rw [show u+1-B=u-B+1 by omega,Geometry.oneStep]
  exact ⟨_,_,e,bitNat b,by simp [Geometry.child,step,Geometry.same]⟩

theorem along (ys : List Bool) (l : B≤u) (h : u+ys.length≤46)
    (p : Geometry.reaches (w.site B).val (u-B) s.val)
    (miss : a.site u≠s) (e : branchHit (unitTape a) () ys u s) : visible B w a := by
  induction ys generalizing s u with
  | nil => exact False.elim e
  | cons b ys ih =>
    rw [List.length_cons] at h
    by_cases q : Pair (a.site u) (step s b)
    · exact Or.inr ⟨u,l,by omega,s,p,(Seam.alternate miss q).2⟩
    have ne : a.site (u+1) ≠ step s b := by
      intro eq
      rw [a.follows] at eq
      exact q (eq ▸ pairStep _ _)
    rw [branchHit] at e
    exact ih (by omega) (by omega) (next l p) ne (e.resolve_left q)

theorem guard (l : B≤44) {c d : Bool}
    (hit : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) c) d)) :
    visible B w a := by
  have eq : step (a.site 44) (a.dir 44)=a.site 45 := (a.follows 44).symm
  rw [eq] at hit
  by_cases same : a.site 45=step (w.site 44) c
  · exact primary l (by decide) ((eq.trans same) ▸ pairStep _ _)
  have reach : Geometry.reaches (w.site B).val (44-B) (w.site 44).val := by
    simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows B (44-B)
  exact Or.inr ⟨45,by omega,le_rfl,_,next l reach,(Seam.alternate same hit).2⟩

theorem atEnd (l : B≤44) {g f : GuardWord} {i : Fin 4}
    (e : Masks.supplies (endAt a g) (endAt w f) i) : visible B w a := by
  have branch {b c d : Bool}
      (eq : step (step (a.site 44) (a.dir 44)) d = step (step (w.site 44) b) c) :
      visible B w a := guard l (eq ▸ pairStep _ _)
  have side {b c : Bool} (eq : step (a.site 44) b = step (w.site 44) c) :
      visible B w a := primary l (by decide) (eq ▸ pairStep _ _)
  unfold Masks.supplies at e
  split at e
  · rcases e with e|⟨e,_⟩ <;> exact branch e
  split at e
  · rcases e with ⟨e,_⟩|⟨e,_⟩ <;> exact branch e
  rcases e with (e|⟨e,_⟩)|e
  · exact side e
  · exact side e
  exact guard l e
end AnyCut
end Suffix
end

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
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
