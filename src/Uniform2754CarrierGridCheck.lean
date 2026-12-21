import Uniform2754CarrierGridIndex

/-! Check one pair of exponents at all sixteen projections. The
candidate numerators need no verified inversion algorithm because
their forward sums must reproduce every projected polynomial. -/
namespace Uniform2754.CarrierGrid
open Alias29.Radix
set_option maxHeartbeats 1800000

structure Verified (b k d a c : ℕ) (p : ℕ → Runs Point) (u y : ℕ → ℕ) : Prop where
  mass : ∀ s : Fin 16, weighted (evaluate k d 1) (p s.val) < 2^(b+1)
  exactSum : ∀ s : Fin 16, weighted (evaluate k d (2^(b+1))) (p s.val) =
    total (fun M => u (number.symm M).val) (decode s)
  bounded : ∀ s : Fin 16, ∀ i ≤ k+d,
    a * unpack (2^(b+1)) (u s.val) i ≤ c * unpack (2^(b+1)) (y s.val) i

theorem checked {b k d a c mx my : ℕ} {p : ℕ → Runs Point} {u y : ℕ → ℕ}
    (ha : 0 < a) (hc : 0 < c) (lx : a*mx ≤ 2^b-1) (ly : c*my ≤ 2^(b+1)-1)
    (ok : check b k d a c mx my p u y = true) :
    Verified b k d a c p u y ∧ ∀ M, low (b+1) mx (k+d+1) (u (number.symm M).val) = true := by
  unfold check at ok
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  refine ⟨⟨fun s => (ok s.val s.isLt).1.1,fun s => ?_,fun s i hi => ?_⟩,fun M => ?_⟩
  · exact (ok s.val s.isLt).1.2.trans (superSum_eq u s)
  · exact compareScaled_le ha hc lx ly (ok s.val s.isLt).2 i (by omega)
  · have h := (ok _ (number.symm M).isLt).2
    simp only [compareScaled,Bool.and_eq_true] at h
    exact h.1.1.1

#print axioms checked
end Uniform2754.CarrierGrid
