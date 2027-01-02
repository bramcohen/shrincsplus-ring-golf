import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def shift (flip : Bool) (z : ℤ) := if flip then -z else z
def pairGap (flip a b c d : Bool) : ℤ :=
  shift flip (2*(((!a).toNat:ℤ)-a.toNat) + b.toNat - (c.toNat:ℤ) + d.toNat - (!b).toNat)

theorem gapCheck : ∀ f a b c d : Bool,
    -4 ≤ pairGap f a b c d ∧ pairGap f a b c d ≤ 4 ∧
    (pairGap (!c) a b c d = 1 → b = a) := by decide +kernel

theorem altBit {s z : Site} {b : Bool} (ne : s ≠ z) (hp : Pair s (Alias29.step z b)) :
    Alias29.step s (!b) = Alias29.step z b := by
  have uniq (c : Bool) (e : Alias29.step z c = Alias29.step s c) : False := by
    apply ne
    apply Fin.ext
    have t := congrArg Fin.val e
    simp only [Alias29.step] at t
    omega
  rcases hp with e|e <;> cases b
  · exact (uniq _ e).elim
  · exact e.symm
  · exact e.symm
  · exact (uniq _ e).elim

theorem pairSite (w y : Path) (t j : ℕ) (b : Bool)
    (ne : y.site (t+1) ≠ Sibling w t)
    (hp : Pair (y.site (t+1)) (Alias29.step (Sibling w t) b)) :
    (releaseFrame w j (t+2)).atSite 0 (y.site (t+2))
      (pairGap (!(w.dir j)) (w.dir t) b (w.dir (t+1)) (y.dir (t+1))) := by
  have key := congrArg Fin.val (altBit ne hp)
  rw [show t+2=t+1+1 by rfl,y.follows]
  unfold FrameOf.atSite releaseFrame
  simp only [orient,size,pow_zero,one_mul,sub_self,add_zero,w.follows]
  simp only [Sibling,Alias29.step] at key
  simp only [Alias29.step,Geometry.same,pairGap,shift]
  split <;> omega
#print axioms pairSite
end

variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def directGap (flip a d : Bool) (hit : Bool) : ℤ :=
  shift flip (((!a).toNat:ℤ)-a.toNat + if hit then 0 else (d.toNat:ℤ)-(!d).toNat)

theorem directCheck : ∀ f a d u : Bool,
    -2 ≤ directGap f a d u ∧ directGap f a d u ≤ 2 ∧ directGap (!a) a d u ≠ 1 :=
  by decide +kernel

def directObservation (w y : Path) (t : ℕ) (u : Bool) :=
  if u then y.site (t+1) = Sibling w t
  else Alias29.step (y.site t) (!(y.dir t)) = Sibling w t

theorem directSite (w y : Path) (t j : ℕ) (u : Bool) (obs : directObservation w y t u) :
    (releaseFrame w j (t+1)).atSite 0 (y.site (t+1))
      (directGap (!(w.dir j)) (w.dir t) (y.dir t) u) := by
  unfold FrameOf.atSite releaseFrame
  simp only [orient,size,pow_zero,one_mul,sub_self,add_zero]
  cases u
  · have key := congrArg Fin.val (show Alias29.step (y.site t) (!(y.dir t)) = Sibling w t from obs)
    simp only [Sibling,Alias29.step] at key
    rw [y.follows,w.follows]
    simp only [Alias29.step,Geometry.same,directGap,shift,Bool.false_eq_true,if_false]
    split <;> omega
  · rw [show y.site (t+1) = Sibling w t from obs,Sibling,w.follows]
    simp only [Alias29.step,Geometry.same,directGap,shift,if_true]
    split <;> omega
#print axioms directSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
