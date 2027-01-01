import HeavyHeadErase2752
import Uniform2752InteriorBandLevels

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
open RootElim
abbrev Rates := ℕ → ∀ i : ℕ, Finset Arc → (Fin i → Fin 3) → ℚ

variable (d : Large.Menu) (r : Rates)

def level (i l : ℕ) (R : Finset Arc) (g : Fin i → Fin 3) :=
  r (min 7 (i+l)) i R g * 26^(i+l) / (Nat.choose (i+l) i : ℚ)

theorem choose_level (i l : ℕ) :
    (Nat.choose (i+l) i : ℚ) * eraseBill d (level r i l) =
      eraseBill d (r (min 7 (i+l)) i) * 26^(i+l) := by
  have pos : 0 < (Nat.choose (i+l) i : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ i+l)
  unfold eraseBill
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun R _ => ?_
  unfold ageBill
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun g _ => ?_
  unfold level
  field_simp

theorem row_nn (h i : ℕ)
    (pos : ∀ R ∈ (d.picks i).image restOf, ∀ g, 0 ≤ r h i R g) :
    0 ≤ eraseBill d (r h i) :=
  sum_nonneg fun R hr => sum_nonneg fun g _ =>
    mul_nonneg (prod_nonneg fun j _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      (pos R hr g)

theorem rows (b : ℕ) (fee : ℚ) (bd : ∀ S ∈ d.sets, d.count S ≤ b)
    (pos : ∀ h ≤ 7, ∀ i, ∀ R ∈ (d.picks i).image restOf, ∀ g, 0 ≤ r h i R g)
    (cap : ∀ h ≤ 7, ∑ i ∈ range (b+1), eraseBill d (r h i) ≤ fee) (n : ℕ) :
    Model.binSum (fun i l => eraseBill d (level r i l)) n ≤ fee * 26^n := by
  let h := min 7 n
  have h7 : h ≤ 7 := min_le_left _ _
  have eq : Model.binSum (fun i l => eraseBill d (level r i l)) n =
      (∑ i ∈ range (n+1), eraseBill d (r h i)) * 26^n := by
    rw [Model.binSum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have e : i+(n-i) = n := by have := mem_range.mp hi; omega
    simpa only [e,h] using choose_level d r i (n-i)
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (cap h h7)
  by_cases le : n ≤ b
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => row_nn d r h i (pos h h7 i))
  refine le_of_eq (sum_subset (range_mono (by omega)) ?_).symm
  intro i _ hi
  have gt : b < i := by simp only [mem_range] at hi; omega
  simp [eraseBill,Family.no_picks d bd gt]
end View

end Late
#print axioms Late.View.choose_level
#print axioms Late.View.row_nn
#print axioms Late.View.rows
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
