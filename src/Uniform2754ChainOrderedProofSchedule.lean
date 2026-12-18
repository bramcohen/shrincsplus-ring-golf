import Uniform2754ChainOrderedProofAlternate
import Uniform2754ChainOrderedProofGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


def guardUnits (r : ℕ) : ℚ := 2^(11-max 7 (44-r))
def ratePer (a : Fin n) : ℚ := max (v.base a) (guardUnits (begins v a)) / 2048

theorem guardUnitsCap (r : ℕ) :
    (r ≤ 33 → guardUnits r=1) ∧ (r ≤ 36 → guardUnits r ≤ 8) ∧ guardUnits r ≤ 16 := by
  unfold guardUnits
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · rw [show 11-max 7 (44-r)=0 by omega,pow_zero]
  · exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num)
      (show 11-max 7 (44-r) ≤ 3 by omega)).trans_eq (by norm_num)
  · exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num)
      (show 11-max 7 (44-r) ≤ 4 by omega)).trans_eq (by norm_num)

theorem rateNN (a : Fin n) : 0 ≤ ratePer v a := by
  unfold ratePer guardUnits
  positivity

theorem rateUnit (lo : 32 ≤ j) (hi : j ≤ 43) (a : Fin n) :
    v.unit a ≤ ratePer v a * 1 := by
  have s := scaleLate k ⟨j+1,by omega⟩ (by simp;omega)
  change degreeScale k.val (j+1)=1 at s
  rw [Population.unit,s,mul_one_div,mul_one]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

def Appointment (a : Fin n) (X : Bucket n) (t : ℕ) : Prop :=
  (∃ i l u, j < i ∧ t=i+1+l ∧
    (siblingFrame (Event.path k x) i).marker (Event.tapes k X) (i+1) l u a) ∨
  (j < t ∧ ∃ b : Bool, (Event.path k (X a)).site t = Reentry.source ((Event.path k x).site t) b) ∨
  (44 ≤ t ∧ Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44) ∧
    (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44)

theorem billed (a : Fin n) (X : Bucket n) (hx : v.H a (X a)) (lo : 32 ≤ j) (hi : j ≤ 43)
    (t : ℕ) (paid : Appointment (k:=k) (j:=j) (x:=x) a X t) :
    begins v a ≤ t ∧ bill v a t ≤ ratePer v a := by
  have st := beginsUpper v a
  rcases paid with ⟨i,l,u,time,rfl,touch⟩|⟨time,b,q⟩|⟨bound,hit,ne⟩
  · exact ⟨by omega,(newMarker v a X hx i l u time lo touch).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))⟩
  · exact ⟨by omega,(sourceFresh v a X hx t b time lo q).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))⟩
  have age := actualAge v a X hx hi hit ne
  refine ⟨by omega,div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by norm_num)⟩
  unfold guardUnits
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms billed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
