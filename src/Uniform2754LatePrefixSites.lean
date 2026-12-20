import Uniform2754LatePrefixLegal
import Uniform2754LatePrefixDirect

/-! Sites to pin before exposing the bit of a newly selected helper.
There is one alternate site per required child, independent of the helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix

def otherSite (s : Site) (b : Bool) : Site :=
  ⟨(s.val+1024+b.toNat)%2049,Nat.mod_lt _ (by decide)⟩

theorem other_spec (s : Site) (b : Bool) :
    otherSite s b ≠ s ∧ Pair (otherSite s b) (Alias29.step s b) := by
  constructor
  · intro eq
    have h := congrArg Fin.val eq
    cases b <;> simp [otherSite] at h <;> omega
  · cases b
    · right
      apply Fin.ext
      simp only [Alias29.step,otherSite,Bool.toNat_true,Bool.toNat_false]
      omega
    · left
      apply Fin.ext
      simp only [Alias29.step,otherSite,Bool.toNat_true,Bool.toNat_false]
      omega

theorem other_only {s u : Site} {b : Bool} (off : u ≠ s)
    (serve : Pair u (Alias29.step s b)) : u = otherSite s b := by
  have ne : u.val ≠ s.val := fun e => off (Fin.ext e)
  apply Fin.ext
  rcases serve with e|e <;> replace e := congrArg Fin.val e <;>
    cases b <;> simp only [Alias29.step,otherSite,Bool.toNat_false,Bool.toNat_true] at e ⊢ <;> omega

def directSite (w : Path) (t : ℕ) (far : Bool) :=
  if far then otherSite (w.site t) (!(w.dir t)) else w.site t

theorem direct_distance (w : Path) (t : ℕ) (far : Bool) :
    distanceAtLeast (w.site t) (directSite w t far)
      (if far then GoalSite.alternate else GoalSite.center).distance := by
  cases far
  · exact fullWrap _
  · obtain ⟨off,p⟩ := other_spec (w.site t) (!(w.dir t))
    exact alternateDistance w t off p

def pairSite (w : Path) (t : ℕ) (z : Bool) := otherSite (Sibling w t) z

theorem pair_distance (w : Path) (t : ℕ) (z : Bool) :
    distanceAtLeast (w.site (t+1)) (pairSite w t z) (if z = w.dir t then 1024 else 1023) :=
  pairDistance w t z (other_spec _ z).1 (other_spec _ z).2

theorem serves_pin (w v : Path) (t : ℕ) (visit : Bool) (obs : serves w v t visit) :
    ∃ far, v.site t = directSite w t far ∧ v.dir t = serviceBit (w.dir t) visit far ∧
      shifted (w.site (t+1)) (v.site (t+1)) (directLift (w.dir t) visit far) := by
  have e : Alias29.step (v.site t) (if visit then v.dir t else !(v.dir t)) =
      Alias29.step (w.site t) (!(w.dir t)) := by
    cases visit
    · exact obs
    · rw [if_pos rfl,←v.follows]; exact obs
  have pair : Pair (v.site t) (Alias29.step (w.site t) (!(w.dir t))) :=
    e ▸ pairStep _ _
  let far := decide (¬Geometry.same (v.site t).val (w.site t).val)
  have raw := eqChild _ _ _ _ e
  obtain ⟨bit,lift⟩ := direct_parent _ _ (w.dir t) (v.dir t) visit raw
  refine ⟨far,?_,bit,?_⟩
  · by_cases same : v.site t = w.site t
    · simp [directSite,far,same,Geometry.same]
    · have ne : ¬Geometry.same (v.site t).val (w.site t).val := by
        intro h
        apply same
        apply Fin.ext
        unfold Geometry.same at h
        omega
      simpa [directSite,far,ne] using other_only same pair
  · rw [w.follows,v.follows]
    unfold shifted
    simp only [Alias29.step,Int.natCast_emod,Int.natCast_add,Int.natCast_mul]
    exact lift

#print axioms serves_pin
#print axioms pair_distance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
