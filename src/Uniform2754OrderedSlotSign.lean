import Uniform2754OrderedSlotCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

theorem fractionsNN (s : ℕ) (a : Fin 4) (h : ℕ) (ks : List ℕ) :
    0 ≤ fractions s a h ks := by
  induction ks generalizing h with
  | nil => exact zero_le_one
  | cons k ks ih =>
    rw [fractions]
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem admissionNN (s : ℕ) (a : Fin 4) (y : Hybrid.Sketch) : 0 ≤ admission s a y := by
  rcases y with _|⟨_,_,h,_,ks⟩
  · exact zero_le_one
  exact fractionsNN s a h ks

theorem admissionsNN (s : ℕ) (m : CarrierFinite.Mask) (ys : List Hybrid.Sketch) :
    0 ≤ admissions s m ys := by
  induction m generalizing ys with
  | nil => cases ys <;> simp [admissions]
  | cons a ds ih =>
    cases ys with
    | nil => exact le_rfl
    | cons y ys => exact mul_nonneg (admissionNN s a y) (ih ys)

theorem visitNN (v : Visit) (b : Bool) : 0 ≤ v.fee 1 b := by
  unfold Visit.fee Wide.Repair.tariff
  unfold Reentry.Partial.Flex.reused Wide.Repair.returned
  split_ifs <;> positivity

theorem Group.nn (u : Group) : 0 ≤ u.price :=
  div_nonneg (mul_nonneg (pow_nonneg (visitNN _ _) _) (pow_nonneg (visitNN _ _) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem Code.nn (c : Code) (s : ℕ) (m : CarrierFinite.Mask) : 0 ≤ c.value s m := by
  refine mul_nonneg (admissionsNN _ _ _) ?_
  generalize c.groups = xs
  induction xs with
  | nil => exact zero_le_one
  | cons u xs ih => exact mul_nonneg u.nn ih

#print axioms Code.nn
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
