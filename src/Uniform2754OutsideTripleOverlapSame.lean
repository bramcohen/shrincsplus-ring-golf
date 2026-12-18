import Uniform2754OutsideTripleExceptionCenter
import Uniform2754OutsideTripleOverlapDirect
import Uniform2754OutsideTripleRepairReuse
import Uniform2754OutsideTripleOverlapPeelLater
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch Function Window _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
variable {k : Fin 3} {j t n b : ℕ} {r x y : Ticket} {a : Bucket n} {i : Fin n}

theorem noSame (hb : b ≤ 1) (hit : At k t r (0,b) (a i))
    (used : Used (Event.tapes k a) (Event.path k r) (t+1) i) : b=1 := by
  let f := firstFrame k r t
  let p := Event.tapes k a
  let w := Event.path k r
  have he : f.atSite 0 (p.pos i (t+1)) (1024+(b:ℤ)) := hit.2.2
  have ha : f.atSite 0 (w.site (t+1)) 1 := anchor k r t
  have al := usedAlias p w used
  cases q : f.reverse <;>
    simp [FrameOf.atSite,Geometry.same,orient,q,size,AliasSite] at he ha al <;> omega

theorem nearParent (hit : At k t r (0,1) (a i)) :
    Parent (Event.tapes k a) (Event.path k r) t i ((Event.path k r).dir t) := by
  let p := Event.tapes k a
  let w := Event.path k r
  have he : (FrameOf.mk (Sibling w t) (!(w.dir t))).atSite 0 (p.pos i (t+1)) 1025 := hit.2.2
  change Parent p w t i (w.dir t)
  cases q : w.dir t <;>
    simp [Parent,Pair,FrameOf.atSite,Geometry.same,orient,q,size,Alias29.step,Fin.ext_iff] at he ⊢ <;> omega

theorem nearDirect (hit : At k t r (0,1) (a i)) :
    DirectBy k (t+1) r (a i) ↔
      (Event.path k r).dir (t+1) = (Event.path k r).dir t ∧
      ((Event.path k (a i)).dir (t+1) = (Event.path k r).dir t ∨
        Event.digits r (t+1) ≤ Event.digits (a i) (t+1)) := by
  let p := Event.tapes k a
  let w := Event.path k r
  obtain ⟨vis,send,_⟩ := nearRole (nearParent hit)
  change (p.pos i (t+1+1)=Sibling w (t+1) ∨
    (Alias29.step (p.pos i (t+1)) (!(p.dir i (t+1)))=Sibling w (t+1) ∧ _)) ↔
    w.dir (t+1)=w.dir t ∧ (p.dir i (t+1)=w.dir t ∨ _)
  rw [vis,send]
  have combine (u v : Bool) (P Q : Prop) :
      ((u=v ∧ P) ∨ ((u= !v ∧ P) ∧ Q)) ↔ (P ∧ (u=v ∨ Q)) := by
    cases u <;> cases v <;> simp
  exact combine _ _ _ _

theorem centerEarlier (hb : b≤1) (le : j≤t+1) (hit : At k t r (0,b) (a i))
    (same : (Event.path k (a i)).site j = (Event.path k r).site j) : j+10 ≤ t := by
  by_contra! bad
  exact centerSilent (e:=(0,b)) (t:=t) (k:=k) (r:=r) (x:=a i) ⟨j,le,by change t+1+0 < j+11;omega,same⟩ ((mem_tokens _).mpr ⟨by simp,hb⟩) hit

#print axioms noSame
#print axioms nearDirect
#print axioms centerEarlier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
