import Uniform2752InteriorJointMarkerFrame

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

theorem liftCoordinate (s : ℕ) (lo : t ≤ s) (hi : s ≤ t+9) (Z : Fin 2049)
    (v : ℤ) (vl : 0 ≤ v) (vh : v ≤ size (s-t))
    (e : same (size (s-t)*X+(1024+v)) Z.val) :
    Ordinary A goalSite s Z := by
  let u := s-9
  have le : u ≤ t := by unfold u; omega
  let target : Tape Unit := ⟨fun _ => goalSite,fun _ => Event.turn r,fun _ _ => rfl⟩
  have rch := tapeReach goalSite (Event.turn r) (fun _ => rfl) u (t-u)
  rw [Nat.add_sub_of_le le] at rch
  obtain ⟨p,pl,ph,ep⟩ := rch
  have mul : size (s-t)*size (t-u) = size (s-u) := by
    rw [← size_add,show s-t+(t-u) = s-u by omega]
  have sm : size (s-u) ≤ 512 := size_mono (show s-u ≤ 9 by unfold u; omega)
  have m0 : 0 ≤ size (s-t) := le_trans (by decide : (0:ℤ) ≤ 1) (size_pos _)
  have lb := mul_nonneg m0 pl
  have ub := mul_le_mul_of_nonneg_left (show p+1 ≤ size (t-u) by omega) m0
  rw [mul_add,mul_one,mul] at ub
  refine ordinaryInterval A target s Z u rfl (size (s-t)*p+v) (by omega) (by omega) ?_
  have big := (Int.ModEq.refl (n := 2049) (size (s-t))).mul
    (show Int.ModEq 2049 (size (t-u)*(goalSite u).val+p) X from ep)
  rw [mul_add,← mul_assoc,mul] at big
  change same (size (s-u)*(goalSite u).val+(1024+(size (s-t)*p+v))) Z.val
  rw [show size (s-u)*(goalSite u).val+(1024+(size (s-t)*p+v)) =
      size (s-u)*(goalSite u).val+size (s-t)*p+(1024+v) by ring]
  exact (big.add (Int.ModEq.refl _)).trans e

theorem markerAway (u : ℕ) (lo : u ≤ t) (hi : t < u+4) (rev : Bool)
    (i : ℕ) (age : i ≤ 7) (l : Fin q) (x : ℤ)
    (hit : (FrameOf.mk (outer (Event.path k r) t) rev).marker (Event.tapes k a) (t+2) i x l) :
    l ∉ center (u+4) := by
  obtain ⟨miss,tie,v,vl,vh,e⟩ := markerCoordinate k a r t rev i age l x hit
  by_cases early : t+2+i ≤ u+4
  · refine crossingSlot k a r t u (t+2+i) l lo (by omega) early miss tie ⟨v,vl,vh,?_⟩
    unfold same at e ⊢
    omega
  have site := liftCoordinate k a r t (t+2+i) (by omega) (by omega) _ v vl vh e
  exact fun mem => site.excludes (atCenter k a r _ l mem) (by omega) (by omega) rfl

#print axioms liftCoordinate
#print axioms markerAway
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
