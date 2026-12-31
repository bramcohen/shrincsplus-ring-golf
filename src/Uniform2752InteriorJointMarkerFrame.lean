import Uniform2752InteriorJointCrossingSlot
import Uniform2752InteriorJointMarkerGap

/-! JointMarkerFrame2752. -/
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
theorem doubleChild (x : Nat) (b c : Bool) :
    (4*(x:Int)+(2*(b.toNat:Int)+c.toNat))%2049 =
      (((2*((2*x+b.toNat)%2049)+c.toNat)%2049:Nat):Int)%2049 := by
  cases b <;> cases c <;> simp <;> omega

theorem reflectMarker (m X Y x : Int) (rev : Bool)
    (xl : 0 ≤ x) (xh : x ≤ m)
    (h : (if rev then X-Y+(m-1) else Y-X)%2049 = (1024+x)%2049) :
    ∃ z : Int, 0 ≤ z ∧ z ≤ m ∧ (X+(1024+z))%2049 = Y%2049 := by
  cases rev with
  | false => refine ⟨x,xl,xh,?_⟩; simp at h; omega
  | true => refine ⟨m-x,by omega,by omega,?_⟩; simp at h; omega
#print axioms doubleChild
#print axioms reflectMarker

local notation "b₀" => Event.turn r t
local notation "b₁" => Event.turn r (t+1)
local notation "w" => Event.path k r

theorem markerCoordinate (rev : Bool) (i : ℕ) (age : i ≤ 7) (l : Fin q) (x : ℤ)
    (hit : (FrameOf.mk (outer w t) rev).marker (Event.tapes k a) (t+2) i x l) :
    let s := t+2+i
    (A.pos l s).val ≠ (goalSite s).val ∧ (A.pos l s).val ≠ arrivalSite k r s ∧
      ∃ v : ℤ, 0 ≤ v ∧ v ≤ size (s-t) ∧
        same (size (s-t)*X+(1024+v)) (A.pos l s).val := by
  intro s
  let m := size i
  obtain ⟨z,zl,zh,eq⟩ := reflectMarker m (m*(outer w t).val) (A.pos l s).val x rev
    hit.1 hit.2.1 hit.2.2
  have out : Int.ModEq 2049 (4*X+(2*((!b₀).toNat:Int)+(!b₀).toNat)) (outer w t).val :=
    doubleChild _ _ _
  have two : Int.ModEq 2049 (4*X+(2*(b₀.toNat:Int)+b₁.toNat)) (goalSite (t+2)).val :=
    doubleChild _ _ _
  obtain ⟨p,pl,ph,ep⟩ := tapeReach goalSite (Event.turn r) (fun _ => rfl) (t+2) i
  have left : Int.ModEq 2049 (4*m*X+3*m*(!b₀).toNat+(1024+z)) (A.pos l s).val := by
    rw [show 4*m*X+3*m*(!b₀).toNat = m*(4*X+(2*((!b₀).toNat:Int)+(!b₀).toNat)) by ring]
    exact (((Int.ModEq.refl m).mul out).add (Int.ModEq.refl _)).trans eq
  have right : Int.ModEq 2049 (4*m*X+m*(2*(b₀.toNat:Int)+b₁.toNat)+p) (goalSite s).val := by
    rw [show 4*m*X+m*(2*(b₀.toNat:Int)+b₁.toNat) = m*(4*X+(2*(b₀.toNat:Int)+b₁.toNat)) by ring]
    exact (((Int.ModEq.refl m).mul two).add (Int.ModEq.refl _)).trans ep
  have sz : size (s-t) = 4*m := by
    rw [show s-t = 2+i by unfold s; omega,size_add]
    rfl
  have sm : 4*m ≤ 512 := by rw [← sz]; exact size_mono (show s-t ≤ 9 by unfold s; omega)
  obtain ⟨neq,tie,h⟩ := markerGap m (4*m*X) (A.pos l s).val (goalSite s).val z p
    b₀ b₁ (Event.turn r s) (size_pos i) sm zl zh pl ph left right
  rw [sz]
  refine ⟨fun e => neq (congrArg Nat.cast e),?_,h⟩
  intro e
  apply tie
  change (A.pos l s).val = ((goalSite s).val + 1024 + (Event.turn r s).toNat)%2049 at e
  omega

#print axioms markerCoordinate
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
