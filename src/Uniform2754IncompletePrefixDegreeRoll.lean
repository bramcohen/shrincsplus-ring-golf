import Uniform2754IncompletePrefixWeighted
import Uniform2754IncompleteReuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {r : Fin q → Spot → ℚ} {w : ℚ} {d c : ℕ} {B : Spot → ℚ} {v : ℕ → ℚ}

theorem degreeRoll (nn : ∀ i z, 0 ≤ r i z) (hw : 0 ≤ w)
    (pos : ∀ z, 0 ≤ B z) (fresh : ∀ m, 0 ≤ v m)
    (T : Finset (Fin q)) (s : Finset Spot) (ys : List (Fin q)) (u : Fin q → Spot)
    (enough : c + ys.length ≤ d + s.card)
    (cap : ∀ i ∈ ys, ∑ z ∈ s, r i z ≤ B (u i))
    (base : ∀ b ⊆ s, c ≤ d+b.card → w * restrictedBill r (unused T ys) b ≤ v b.card) :
    w * restrictedBill r T s ≤ SheetMass.reuse B v (ys.map u) s.card := by
  induction ys generalizing T s with
  | nil => rw [List.map_nil,SheetMass.reuse]; exact base s (Subset.refl _) (by simpa using enough)
  | cons i ys ih =>
    rw [List.length_cons] at enough
    refine (mul_le_mul_of_nonneg_left (consume nn i T s) hw).trans ?_
    have tail (a) (ha : a ∈ ys) := cap a (List.mem_cons_of_mem _ ha)
    rw [List.map_cons,SheetMass.reuse,mul_add]
    refine add_le_add (ih (T.erase i) s (by omega) tail base) ?_
    by_cases empty : s.card = 0
    · rw [if_pos empty,zero_mul,card_eq_zero.mp empty,sum_empty,mul_zero]
    rw [if_neg empty]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap i (by simp)) (SheetMass.reuseNN pos fresh _ _))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun z hz => ?_
    have e := card_erase_add_one hz
    rw [mul_left_comm w,←card_erase_of_mem hz]
    refine mul_le_mul_of_nonneg_left (ih (T.erase i) (s.erase z) (by omega) ?_
      (fun b hb => base b (hb.trans (erase_subset z s)))) (nn i z)
    intro a ha
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset z s) (fun y _ _ => nn a y)).trans (tail a ha)

#print axioms degreeRoll
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
