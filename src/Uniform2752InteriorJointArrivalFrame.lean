import Uniform2752InteriorJointPhysicalExclusion
import Uniform2752InteriorJointExtraExclude

/-! JointArrivalFrame2752. -/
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

theorem arrivalCoordinate (s : ℕ) (lo : t ≤ s) (l : Fin q) (hit : l ∈ arrive k a r s) :
    ∃ v : ℤ, 0 ≤ v ∧ v ≤ size (s-t) ∧
      same (size (s-t)*X+(1024+v)) (A.pos l s).val := by
  have e := tapeReach goalSite (Event.turn r) (fun _ => rfl) t (s-t)
  rw [Nat.add_sub_of_le lo] at e
  obtain ⟨p,pl,ph,hp⟩ := e
  have eq : (A.pos l s).val = ((goalSite s).val+1024+(Event.turn r s).toNat)%2049 :=
    (mem_filter.mp hit).2.1
  have bit := Bool.toNat_le (Event.turn r s)
  refine ⟨p+(Event.turn r s).toNat,by omega,by omega,?_⟩
  rw [eq]
  unfold same at hp ⊢
  omega

theorem arrivalOrdinary (l : Fin q) (hit : l ∈ arrive k a r t) :
    Ordinary A goalSite t (A.pos l t) := by
  let target : Tape Unit := ⟨fun _ => goalSite,fun _ => Event.turn r,fun _ _ => rfl⟩
  obtain ⟨v,lo,hi,e⟩ := arrivalCoordinate k a r (t-9) t (by omega) l hit
  exact ordinaryInterval A target t _ _ rfl v lo
    (hi.trans (size_mono (show t-(t-9) ≤ 9 by omega))) e

theorem physicalExtra (s : ℕ) (lo : t ≤ s) (hi : s < t+4)
    (l : Fin q) (hit : l ∈ arrive k a r s) : ExtraAt A goalSite t s l := by
  rw [enter] at hit
  refine ⟨lo,hi,arrivalOrdinary k a r s l ?_,atCenter k a r (s+1) l (mem_sdiff.mp hit).1⟩
  rwa [enter]

theorem frameArrival (x : Record (Fin q)) (lo : t ≤ x.date)
    (src : alt 0 (size (x.date-t)) ((A.pos x.label x.date).val-size (x.date-t)*X))
    (s : ℕ) (lt : x.date < s) (hi : s ≤ t+9) (l : Fin q) (hit : l ∈ arrive k a r s) :
    Framed A x ⟨l,s,none⟩ := by
  obtain ⟨v,vl,vh,e⟩ := arrivalCoordinate k a r t s (by omega) l hit
  obtain ⟨u,ul,uh,eu⟩ := src
  refine ⟨false,X,x.date-t,u,ul,uh.trans (size_mono (by dsimp; omega)),eu,
    v,vl,vh.trans (size_mono (show s-t ≤ 9 by omega)),?_⟩
  change same (1024+v) ((A.pos l s).val-size (x.date-t+(s-x.date))*X)
  rw [show x.date-t+(s-x.date) = s-t by omega]
  unfold same at e ⊢
  omega

#print axioms arrivalCoordinate
#print axioms arrivalOrdinary
#print axioms physicalExtra
#print axioms frameArrival
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
