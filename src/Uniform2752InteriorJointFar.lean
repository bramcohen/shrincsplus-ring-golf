import Uniform2752InteriorParamPlace
import Uniform2752InteriorFoldGuardSep
import Uniform2752InteriorFoldNearXGlue
import Uniform2752InteriorBandLateForest

/-! JointFar2752. Guard labels cannot supply any final-day forest marker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.Cover
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {q : ℕ} {H : Type}

theorem sharedForward {k : Fin 3} {a : Bucket q} {r : Ticket} {L : Placement q}
    (h : shared k a r L) : L.reverse = fun _ => false := by
  rcases h with ⟨rfl,_⟩ | ⟨x,l,_,_,_,cases⟩
  · rfl
  rcases cases with ⟨f,_,_,t,_,rfl⟩ | ⟨_,_,t,_,rfl⟩ <;> rfl

theorem placementForward (k : Fin 3) (a : Bucket q) (r : Ticket) :
    (placement k a r).reverse = fun _ => false := by
  by_cases event : interiorD k q a r
  · exact sharedForward (placed event)
  · simp [placement,event,plain]

theorem forbiddenSupport {z : ℤ} (h : Support z) : Near.Forbidden z := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,by omega,e⟩

theorem farLinear (P X Y O B Z : Int) (d b : Bool)
    (sib : Y % 2049 = (X + 1 - 2*(d.toNat : Int)) % 2049)
    (outer : O = (2*Y + ((!d).toNat : Int)) % 2049)
    (edge : B = (2*P + (b.toNat : Int)) % 2049)
    (hit : (B-O) % 2049 = (1024+((1-d.toNat : Nat) : Int)) % 2049)
    (bad : Z % 2049 = (P-X) % 2049)
    (small : (-3 ≤ Z ∧ Z ≤ 3) ∨ Z = 512 ∨ Z = -512 ∨ Z = 513 ∨ Z = -513 ∨
      Z = 1023 ∨ Z = -1023 ∨ Z = 1024 ∨ Z = -1024) : False := by
  have eq : (2*Z+(b.toNat : Int)) % 2049 = (1028-6*(d.toNat : Int)) % 2049 := by
    clear small
    cases d <;> simp at * <;> omega
  clear sib outer edge hit bad
  have vals : Z = -3 ∨ Z = -2 ∨ Z = -1 ∨ Z = 0 ∨ Z = 1 ∨ Z = 2 ∨ Z = 3 ∨
      Z = 512 ∨ Z = -512 ∨ Z = 513 ∨ Z = -513 ∨ Z = 1023 ∨ Z = -1023 ∨
      Z = 1024 ∨ Z = -1024 := by clear eq; omega
  clear small
  revert eq
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b <;> cases d <;> decide

theorem lastAway (w : Path) (P : Site) (b : Bool)
    (hit : (FrameOf.mk (outer w 43) false).atSite 0 (step P b)
      (1024 + ((1-(w.dir 43).toNat : ℕ) : ℤ))) :
    ¬ Near.Forbidden ((P.val : ℤ) - (w.site 44).val) := by
  rintro ⟨Z,small,bad⟩
  have sib : Geometry.same (Sibling w 43).val
      ((w.site 44).val + (1:ℤ)-2*(w.dir 43).toNat) := by
    rw [show 44=43+1 by decide,w.follows]
    unfold Sibling
    cases c : w.dir 43 <;> simp [Geometry.same,step]
    omega
  refine farLinear P.val (w.site 44).val (Sibling w 43).val (outer w 43).val
    (step P b).val Z (w.dir 43) b sib ?_ ?_ ?_ bad small
  · simp [outer,step,Int.natCast_emod]
  · simp [step,Int.natCast_emod]
  · simpa only [FrameOf.atSite,Geometry.orient,Geometry.size,pow_zero,one_mul,
      Bool.false_eq_true,↓reduceIte,Geometry.same] using hit

theorem forestAway (p : Tapes H) (w : Path) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44)
    {A : EndTree.Term} (inF : A ∈ EndTree.forest (44-t) (1-(w.dir 43).toNat))
    {m : EndTree.Mark} (inA : m ∈ A) (l : H)
    (day : t+2+m.1 = 45)
    (hit : (FrameOf.mk (outer w t) false).marker p (t+2) m.1 m.2 l) :
    ¬ Near.Forbidden ((p.pos l 44).val - ((w.site 44).val : ℤ)) := by
  have edge : step (p.pos l 44) (p.dir l 44) = p.pos l 45 := (p.follows l 44).symm
  have atX := hit.2.2
  rw [day] at atX
  by_cases last : t = 43
  · subst t
    simp only [EndTree.forest,show 44-43 = 1 by decide,↓reduceIte,mem_singleton] at inF
    subst A
    rw [mem_singleton] at inA
    subst m
    rw [← edge] at atX
    exact lastAway w _ _ atX
  · intro bad
    let g := t-35
    have low : 1 ≤ g := by unfold g; omega
    have high : g ≤ 7 := by unfold g; omega
    have ht : 34+1+g = t := by unfold g; omega
    have age : 8-g = m.1 := by omega
    have entry : Near.Entry (outer w (34+1+g)) (8-g) (p.pos l 45) := by
      rw [ht,age]
      exact Near.marker_entry (FrameOf.mk (outer w t) false) m.1 (by omega) m.2
        hit.1 hit.2.1 _ atX
    have eight := (Near.sep45 w g low (by omega) _ entry _ _ edge bad).1
    omega

#print axioms sharedForward
#print axioms placementForward
#print axioms forbiddenSupport
#print axioms farLinear
#print axioms lastAway
#print axioms forestAway
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
