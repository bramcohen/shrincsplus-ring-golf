import Uniform2752InteriorHistoryTape
import Uniform2752InteriorBandReleaseExcess
import Uniform2752InteriorBandLabelStep

/-! Translate the uniform averages into the two units used by the
matching proof. A fresh start excludes only the target owner. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch Labels BandSites
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem released_cost (x n y : ℕ) :
    2048 * avg (fun w => if endpoint x n w = y then (1 : ℚ) else 0) ≤
      Fresh.released (2^n*x) n y := by
  have bound : (fiber x n y).card ≤ (Fresh.fiber (2^n*x) (2^n) y).card := by
    refine card_le_card_of_injOn (fun b => 2^n*x + encode n b) ?_ ?_
    · intro b hb
      have eq := (mem_filter.mp hb).2
      rw [endpoint,mul_comm x] at eq
      exact mem_filter.mpr ⟨mem_Ico.mpr
        ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (small n b) _⟩,eq⟩
    · intro b _ c _ eq
      exact faithful n (Nat.add_left_cancel eq)
  rw [avg_endpoint,← mul_div_assoc,Fresh.released]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)) (by positivity)

theorem edge_cost {x y : Site} (before : x.role.date < y.role.date)
    (fit : y.role.date ≤ x.role.date + 10 →
      reaches x.point.val (y.role.date-x.role.date) y.point.val →
      ∃ t, x.role.root = some t ∧ t.val + (if y.role = .guard then 9 else 10) ≤ y.role.date) :
    avg (fun w => if endpoint x.point.val (y.role.date-x.role.date) w = y.point.val
      then (1 : ℚ) else 0) ≤ excess x y / 2048 + 1 / 2048 := by
  rw [← add_div,add_comm,le_div_iff₀ (by norm_num),mul_comm]
  exact (released_cost _ _ _).trans (Fresh.edge_cap before fit)

variable {u : ℕ}

def offOwners (w : Fin u) := univ.erase w

theorem owner_cost (w : Fin u) (n y : ℕ) :
    2048 * avg (fun p : ↥(offOwners w) × Bits n =>
      if endpoint p.1.val.val n p.2 = y then (1 : ℚ) else 0) ≤ Fresh.rate u w.val n y := by
  let good := univ.filter (fun p : ↥(offOwners w) × Bits n => endpoint p.1.val.val n p.2 = y)
  have bound : good.card ≤ (Fresh.ownerPairs u w.val (2^n) y).card := by
    refine card_le_card_of_injOn (fun p => (p.1.val.val,encode n p.2)) ?_ ?_
    · intro p hp
      have ne := (mem_erase.mp p.1.property).1
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_erase.mpr ⟨fun h => ne (Fin.ext h),mem_range.mpr p.1.val.isLt⟩,
          mem_range.mpr (small n p.2)⟩,(mem_filter.mp hp).2⟩
    · intro p _ r _ eq
      exact Prod.ext (Subtype.ext (Fin.ext (congrArg Prod.fst eq)))
        (faithful n (congrArg Prod.snd eq))
  have card : Fintype.card ↥(offOwners w) = u-1 := by
    rw [Fintype.card_coe,offOwners,card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin]
  rw [avg,Fintype.card_prod,card,bitCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← mul_div_assoc,Fresh.rate]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)) (by positivity)

#print axioms released_cost
#print axioms edge_cost
#print axioms owner_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
