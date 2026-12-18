import Uniform2754OutsideTriplePhysicalCarry
import Uniform2754OutsideTriplePhysicalDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

variable {j n t : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}
abbrev moment (j : ℕ) (v : Names n) := j+1+near v.1

private theorem farOfFrame {f : FrameOf} {u b : Site} {d : ℕ} (lo : d ≤ 1)
    (p : f.atSite d u (1024+size d))
    (q : ∃ x : ℕ,2^d ≤ x ∧ x < 2^(d+1) ∧ f.atSite d b x) :
    alt (-1) 2 ((u.val:ℤ)-b.val) := by
  obtain ⟨x,l,h,q⟩ := q
  have z : 0 ≤ (x:ℤ) - size d ∧ (x:ℤ) - size d ≤ 1 := by
    interval_cases d <;> norm_num [size] at * <;> omega
  cases e : f.reverse
  · refine ⟨size d-x,by omega,by omega,?_⟩
    simp only [FrameOf.atSite,orient,e,Bool.false_eq_true,if_false,Geometry.same] at p q ⊢
    omega
  · refine ⟨1+(x:ℤ)-size d,by omega,by omega,?_⟩
    simp only [FrameOf.atSite,orient,e,if_true,Geometry.same] at p q ⊢
    omega

theorem nearFar (h : pins j k a r v) :
    Far (Event.tapes k a) (Event.path k r) (moment j v) (v.2 2) :=
  farOfFrame (f:=firstFrame k r j) (shapes v.1).2.1 h.2.2.2.2.2
    (cone (anchor k r j) (near v.1))

theorem prior (h : pins j k a r v) (lt : t < moment j v) (lo : moment j v ≤ t+4)
    (b c : Bool) : step ((Event.tapes k a).pos (v.2 2) t) b ≠ step ((Event.path k r).site t) c := by
  intro e
  by_cases he : (Event.tapes k a).pos (v.2 2) t = (Event.path k r).site t
  · have f := noActivationFromCenter _ _ he (moment j v-t) (by omega)
    rw [Nat.add_sub_of_le lt.le] at f
    exact f (nearFar h)
  have z := separated _ _ (aliasFar _ _ he e) (nearFar h) lt
  omega

private theorem outwardOff (h : pins j k a r v)
    (out : Physical.bit j k r v.1 (fun i => a (v.2 i)) = false)
    (lt : moment j v < t) (hi : t ≤ moment j v+4) :
    (Event.tapes k a).pos (v.2 2) t ≠ (Event.path k r).site t := by
  intro e
  have e' : (Event.path k (a (v.2 2))).site t = (Event.path k r).site t := e
  have hc := (shapes v.1).2.1
  unfold moment at lt hi
  obtain ⟨x,l,u,z⟩ := cone (anchor k r j) (t-(j+1))
  rw [Nat.add_sub_of_le (by omega : j+1 ≤ t),←e'] at z
  by_cases early : t=j+2
  · have h0 : near v.1 = 0 := by omega
    have tag : (firstFrame k r j).atSite (near v.1)
        ((Event.path k (a (v.2 2))).site (j+1+near v.1)) (1024+size (near v.1)) := h.2.2.2.2.2
    have b := congrArg (firstFrame k r j).turnBit out
    unfold Physical.bit at b
    rw [unturn] at b
    have p := (firstFrame k r j).stepSite tag false
    rw [←b,←Path.follows] at p
    rw [h0,Nat.add_zero,show j+1+1=t by omega] at p
    rw [show t-(j+1)=1 by omega] at l u z
    norm_num [FrameOf.atSite,Geometry.same,size] at p l u z
    omega
  have w := Physical.continuingEarly (i:=2) (d:=t-(j+1)) h (by omega) (by omega)
    (Or.inl ⟨l,u⟩) (by rw [Nat.add_sub_of_le (by omega : j+1 ≤ t)]; exact z)
  exact Bool.noConfusion (out.symm.trans w.2.1)

theorem later (h : pins j k a r v)
    (out : Physical.bit j k r v.1 (fun i => a (v.2 i)) = false)
    (lt : moment j v < t) (hi : t ≤ moment j v+4)
    (b c : Bool) : step ((Event.tapes k a).pos (v.2 2) t) b ≠ step ((Event.path k r).site t) c := by
  intro e
  have z := separated _ _ (nearFar h) (aliasFar _ _ (outwardOff h out lt hi) e) lt
  omega

#print axioms prior
#print axioms later
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
