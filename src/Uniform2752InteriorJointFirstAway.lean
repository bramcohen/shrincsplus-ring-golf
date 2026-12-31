import Uniform2752InteriorJointMarkerAway
import Alias29ContactsMarkDistinct

/-! JointFirstAway2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Contacts.BandOrder
variable (a : Bucket q) (r : Ticket) (t : ℕ)
local notation "goalSite" => (Event.path k r).site
local notation "center" => centersAt k a r
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Contacts.Cover Helpers
local notation "A" => orderTape k a
local notation "X" => ((goalSite t).val : ℤ)
local notation "base" => Sibling (Event.path k r) t
local notation "b₀" => Event.turn r t
local notation "p" => Event.tapes k a

theorem firstOrdinary (rev : Bool) (i : ℕ) (age : i ≤ 8) (l : Fin q) (x : ℤ)
    (hit : (FrameOf.mk base rev).marker p (t+1) i x l) :
    Ordinary A goalSite (t+1+i) (A.pos l (t+1+i)) := by
  let m := size i
  obtain ⟨z,zl,zh,eq⟩ := reflectMarker m (m*base.val) (A.pos l (t+1+i)).val x rev
    hit.1 hit.2.1 hit.2.2
  have sib : Int.ModEq 2049 (2*X+(!b₀).toNat) base.val := by
    change (2*X+(!b₀).toNat)%2049 = (((2*(goalSite t).val+(!b₀).toNat)%2049 : ℕ) : ℤ)%2049
    omega
  have sz : size (t+1+i-t) = 2*m := by
    rw [show t+1+i-t = 1+i by omega,size_add]
    rfl
  refine liftCoordinate k a r t (t+1+i) (by omega) (by omega) _
    (m*(!b₀).toNat+z) ?_ ?_ ?_
  · cases b₀ <;> simp <;> omega
  · rw [sz]
    cases b₀ <;> simp <;> omega
  rw [sz,show 2*m*X+(1024+(m*(!b₀).toNat+z)) = m*(2*X+(!b₀).toNat)+(1024+z) by ring]
  exact (((Int.ModEq.refl m).mul sib).add (Int.ModEq.refl _)).trans eq

variable {J : Type} (rev : Bool) (age : J → ℕ) (coord : J → ℤ) (label : J → Fin q)
local notation "F" => FrameOf.mk base rev
local notation "date" => (fun j => t+1+age j)

theorem firstAway (u e : ℕ) (lo : u ≤ t) (hi : t < u+4) (cap : (exits k a r u 4).card ≤ e)
    (lim : ∀ j, age j ≤ 8) (inj : Function.Injective fun j => (age j,coord j))
    (hit : ∀ j, F.marker p (t+1) (age j) (coord j) (label j))
    (j : J) (P : Finset J) (past : ∀ i ∈ P, i ≠ j ∧ age i ≤ age j) :
    let E := firstExcluded u (date j) (center u) (exits k a r u 4) (P.image label)
    (if date j ≤ u+10 then (center u).card else (center u).card-e) + P.card ≤ E.card ∧
      label j ∉ E := by
  intro E
  have small (i) := Nat.le_trans (lim i) (by decide : 8 ≤ 9)
  have one := FrameOf.injectiveMarks age coord label hit small inj
  have ord (i) := firstOrdinary k a r t rev _ (lim i) _ _ (hit i)
  have prev : ∀ l ∈ P.image label, ∃ s, u ≤ s ∧ s ≤ date j ∧ Ordinary A goalSite s (A.pos l s) := by
    intro l hl
    obtain ⟨i,hp,rfl⟩ := mem_image.mp hl
    have := (past i hp).2
    exact ⟨t+1+age i,by omega,by dsimp; omega,ord i⟩
  have fresh : ∀ l ∈ P.image label, A.pos l (date j) ≠ A.pos (label j) (date j) := by
    intro l hl eq
    obtain ⟨i,hp,rfl⟩ := mem_image.mp hl
    have same : p.pos (label i) (date j) = p.pos (label j) (date j) := eq
    have second : F.marker p (t+1) (age j) (coord j) (label i) := by
      refine ⟨(hit j).1,(hit j).2.1,?_⟩
      rw [same]
      exact (hit j).2.2
    obtain ⟨h,g⟩ := FrameOf.oneMark (hit i) second (small i) (small j)
    exact (past i hp).1 (inj (Prod.ext h g))
  have bound := lim j
  obtain ⟨card,avoid⟩ := first_exclusion (atCenter k a r u) cap
    (staysThrough k a r u) prev (ord j) (by omega) (by omega) fresh
  rw [card_image_of_injective _ one] at card
  exact ⟨card,fun h => avoid _ h rfl⟩

#print axioms firstOrdinary
#print axioms firstAway
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
