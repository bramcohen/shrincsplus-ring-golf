import Uniform2752InteriorJointArrivalFrame

/-! JointCrossingSlot2752. -/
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
theorem atDirect (v x : Nat) (b : Bool) (h : v = (x+1024+(!b).toNat)%2049) (hx : x < 2049) :
    v ≠ x ∧ v ≠ (x+1024+b.toNat)%2049 ∧
    ∃ j : Int, 0 ≤ j ∧ j ≤ 1 ∧ (1024+j)%2049 = (v-(x:Int))%2049 := by
  refine ⟨?_,?_,(!b).toNat,?_,?_,?_⟩ <;> cases b <;> simp_all <;> omega

theorem atOuter (v x : Nat) (b c : Bool)
    (h : v = ((2*x+(!b).toNat)%2049+1024+(!b).toNat)%2049) :
    v ≠ (2*x+b.toNat)%2049 ∧ v ≠ ((2*x+b.toNat)%2049+1024+c.toNat)%2049 ∧
    ∃ j : Int, 0 ≤ j ∧ j ≤ 2 ∧ (1024+j)%2049 = (v-2*(x:Int))%2049 := by
  refine ⟨?_,?_,2*((!b).toNat:Int),?_,?_,?_⟩ <;> cases b <;> cases c <;> simp_all <;> omega
#print axioms atDirect
#print axioms atOuter

theorem crossingSlot (u s : ℕ) (l : Fin q) (low : u ≤ t) (ht : t ≤ s) (high : s ≤ u+4)
    (miss : (A.pos l s).val ≠ (goalSite s).val)
    (tie : (A.pos l s).val ≠ arrivalSite k r s)
    (src : alt 0 (size (s-t)) ((A.pos l s).val-size (s-t)*X)) :
    l ∉ center (u+4) := by
  intro mem
  by_cases eq : s = u+4
  · subst s
    exact miss (congrArg Fin.val (atCenter k a r _ l mem))
  rcases endingArrival k a r u s (by omega) (by omega) l mem with old|⟨i,lo,hi,hit⟩
  · exact miss (congrArg Fin.val old)
  rcases lo.eq_or_lt with e|lt
  · subst i
    exact tie (mem_filter.mp hit).2.1
  let x : Record (Fin q) := ⟨l,s,some t⟩
  have h := frameArrival k a r t x ht src i lt (by omega) l hit
  exact h.distinct lt (show i ≤ s+9 by omega) rfl

theorem directAway (u : ℕ) (lo : u ≤ t) (hi : t < u+4) (l : Fin q)
    (hit : A.pos l t = siteD (Event.path k r) t) : l ∉ center (u+4) := by
  obtain ⟨m,h,e⟩ := atDirect (A.pos l t).val (goalSite t).val (Event.turn r t)
    (congrArg Fin.val hit) (goalSite t).isLt
  apply crossingSlot k a r t u t l lo le_rfl hi.le m h
  rw [Nat.sub_self,show size 0 = 1 from rfl,one_mul]
  exact e

theorem outerAway (u : ℕ) (lo : u ≤ t) (hi : t < u+4) (l : Fin q)
    (hit : A.pos l (t+1) = siteO (Event.path k r) t) : l ∉ center (u+4) := by
  obtain ⟨m,h,e⟩ := atOuter (A.pos l (t+1)).val (goalSite t).val
    (Event.turn r t) (Event.turn r (t+1)) (congrArg Fin.val hit)
  apply crossingSlot k a r t u (t+1) l lo (by omega) hi m h
  rw [show t+1-t = 1 by omega]
  exact e

#print axioms crossingSlot
#print axioms directAway
#print axioms outerAway
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
