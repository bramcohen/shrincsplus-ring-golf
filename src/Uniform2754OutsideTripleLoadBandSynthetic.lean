import Uniform2754OutsideTripleExceptionVisit
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OutsideTriplePhysicalCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Cover Paths Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : Fin 3} {r x : Ticket} {t : ℕ} {e : Token}
private theorem syntheticFarToken (paid : ClassAt k t r false x) (tok : e ∈ tokens) (a : At k t r e x) :
    e.1 = 9 ∧ e.2 ≤ 255 := by
  obtain ⟨u,v⟩ := (mem_tokens _).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at *
  have mark := a.2.2
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have startAt : (firstFrame k r t).atSite 0 (p.pos 0 (t+1+0)) (1024+(2:ℤ)) := paid
  cases i with
  | zero =>
    have eq : Geometry.same (1024+(2:ℤ)) (1024+j) := Eq.trans (Eq.symm startAt) mark
    norm_num [Geometry.same] at eq v
    omega
  | succ i =>
    have q := FrameOf.advanceSite (f:=firstFrame k r t) (p:=p) (t:=t+1) (a:=0) startAt (i+1)
    rw [Nat.zero_add] at q
    obtain ⟨z,l,h,g⟩ := Geometry.lift q
    have eq : Geometry.same z (1024+j) := Eq.trans g mark
    have s := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at s
    have jj : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast v
    rw [size_succ] at jj
    have := size_pos i
    unfold Geometry.same at eq
    by_cases small : i ≤ 7
    · have d := size_mono small
      change size i ≤ 128 at d
      omega
    omega



theorem farVisitNoMarker (far : ClassAt k t r false x) (visit : enters k t r x)
    (tok : e ∈ tokens) : ¬ At k t r e x := by
  intro m
  obtain ⟨i,u⟩ := syntheticFarToken far tok m
  refine visitSilent visit tok ?_ m
  simp [lower,i,size]
  omega

private theorem reclass {f : FrameOf} {y z : Site} {b : Bool}
    (u : f.atSite 1 y 3) (h : f.atSite 1 z 1026)
    (v : b = !f.reverse) : (FrameOf.mk y b).atSite 0 z 1026 := by
  cases a : f.reverse <;>
    simp [FrameOf.atSite,orient,Geometry.same,size,v,a] at u h ⊢ <;> omega

variable {n j : ℕ} {v : Names n} {a : Bucket n}

/-- The site classification is independent of the synthetic outgoing bit. -/
theorem syntheticFar (pin : pins j k a r v) (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false) :
    ClassAt k (j+1) r false (a (v.2 2)) := by
  have pos : (firstFrame k r j).atSite (Triple.near v.1)
      ((Event.path k (a (v.2 2))).site (j+1+Triple.near v.1)) (1024+size (Triple.near v.1)) :=
    pin.2.2.2.2.2
  rw [gen] at pos
  have eq : (firstFrame k r j).turnBit true = !((Event.path k r).dir (j+1)) := by
    rw [turn]
    cases b : (firstFrame k r j).reverse <;> simp [FrameOf.turnBit,b]
  have z := (firstFrame k r j).stepSite (anchor k r j) true
  rw [eq] at z
  exact reclass (f:=firstFrame k r j) (y:=Sibling (Event.path k r) (j+1))
    (b:= !((Event.path k r).dir (j+1))) z pos (by
      rw [turn]
      cases b : (firstFrame k r j).reverse <;> simp [FrameOf.turnBit,b])

/-- Favorable generation-one synthetic label. Its prescribed direction
enters a child of the target, excluding markers at every probe depth. -/
theorem syntheticClear (pin : pins j k a r v) (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (inward : Physical.bit j k r v.1 (fun i => a (v.2 i)) = true)
    (tok : e ∈ tokens) : ¬ At k (j+1) r e (a (v.2 2)) := by
  have far := syntheticFar pin gen turn
  have vis : enters k (j+1) r (a (v.2 2)) := by
    have toTarget := (firstFrame k r j).stepSite (anchor k r j) false
    rw [←turn,←Path.follows] at toTarget
    have target : (firstFrame k r j).atSite (Triple.near v.1)
        ((Event.path k r).site (j+1+1)) (size (Triple.near v.1)) := by rw [gen]; exact toTarget
    have h := Physical.inwardShared pin inward target
    rw [gen] at h
    unfold enters
    cases b : (firstFrame k r j).turnBit false
    · rw [b] at h; exact Or.inl h
    rw [b] at h; exact Or.inr h
  exact farVisitNoMarker far vis tok

#print axioms syntheticFar
#print axioms syntheticClear
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
