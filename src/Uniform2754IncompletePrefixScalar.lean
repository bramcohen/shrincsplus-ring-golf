import Uniform2754IncompletePrefixWeighted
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
variable {p : ℚ} {r : Fin q → Spot → ℚ} {B : Fin q → ℚ}

theorem scalarRoll (hp : 0 ≤ p) (nn : ∀ i z, 0 ≤ r i z) (pos : ∀ i, 0 ≤ B i)
    (ys : List (Fin q)) (s : Finset Spot) (cap : ∀ i ∈ ys, ∑ z ∈ s, r i z ≤ B i) :
    p^ys.length * Extra.roll p r ys s ≤
      p^s.card * (ys.map fun i => p+B i).prod := by
  induction ys generalizing s with
  | nil => simp [Extra.roll]
  | cons i ys ih =>
    let P := (ys.map fun i => p+B i).prod
    have pn : 0 ≤ P := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact add_nonneg hp (pos a)
    have tail (a) (h : a ∈ ys) := cap a (List.mem_cons_of_mem _ h)
    have take (z) (hz : z ∈ s) :
        p^(ys.length+1) * (r i z * Extra.roll p r ys (s.erase z)) ≤ r i z * (p^s.card * P) := by
      have lim := ih (s.erase z) (fun a ha =>
        (sum_le_sum_of_subset_of_nonneg (erase_subset z s) (fun b _ _ => nn a b)).trans (tail a ha))
      rw [←card_erase_add_one hz,pow_succ,pow_succ]
      exact le_trans (le_of_eq (by ring))
        ((mul_le_mul_of_nonneg_left lim (mul_nonneg (nn i z) hp)).trans (le_of_eq (by unfold P; ring)))
    have all := sum_le_sum take
    rw [←sum_mul] at all
    have lim := all.trans (mul_le_mul_of_nonneg_right (cap i (by simp)) (mul_nonneg (pow_nonneg hp _) pn))
    rw [Extra.roll,List.length_cons,mul_add,mul_sum,List.map_cons,List.prod_cons]
    rw [pow_succ',mul_assoc]
    have skip := mul_le_mul_of_nonneg_left (ih s tail) hp
    rw [pow_succ'] at lim
    exact (add_le_add skip lim).trans (le_of_eq (by unfold P; ring))

#print axioms scalarRoll
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
