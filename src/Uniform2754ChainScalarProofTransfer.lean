import Uniform2754ChainScalarProofTail
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

abbrev Rates := ℕ → ℕ → ℕ → ℚ

def run (R : Rates) (f : ℕ → ℚ) (k j : ℕ) :=
  ∑ i ∈ range (k+j+1), eg x j * R k j i * f i

structure Upper (R : Rates) : Prop where
  nn : ∀ k j i, i ≤ k+j → 0 ≤ R k j i
  mass : ∀ k j, (∑ i ∈ range (k+j+1), R k j i) ≤ 6^j

theorem egNN (j : ℕ) : 0 ≤ eg x j := by
  have := xp
  unfold eg
  positivity

theorem run_bound {R : Rates} (a : Upper R) (k j : ℕ)
    (f : ℕ → ℚ) (M : ℚ) (nn : 0 ≤ M) (cap : ∀ i ≤ k+j, f i ≤ M) :
    run R f k j ≤ eg (6*x) j * M := by
  calc
    run R f k j ≤ ∑ i ∈ range (k+j+1), eg x j * R k j i * M := by
      apply sum_le_sum
      intro i hi
      have si := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (cap i si) (mul_nonneg (egNN _) (a.nn k j i si))
    _ ≤ eg x j * 6^j * M := by
      rw [←sum_mul,←mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.mass k j) (egNN _)) nn
    _ = _ := by unfold eg;rw [mul_pow];ring

def pair (R : Rates) (k j l : ℕ) :=
  eg x k * run R (fun i => run R guard i l) k j

def overflow (R : Rates) :=
  ∑ i ∈ range 67, ∑ k ∈ range (i+11+1), ∑ j ∈ range (i+11-k+1), pair R k j (i+11-k-j)

theorem overflow_le {R : Rates} (a : Upper R) : overflow R ≤ tail := by
  apply priceTail (fun n k j => pair R k j (n-k-j))
  intro n _ _ k hk j hj
  let l := n-k-j
  have nl : 0 ≤ eg (6*x) l := by have := xp; unfold eg; positivity
  have guardMax (i : ℕ) (hi : i ≤ k+j) : run R guard i l ≤ eg (6*x) l * guard n := by
    exact run_bound a i l guard (guard n) (guardNN n)
      (fun r hr => guardLe (by unfold l at hr; omega))
  have price := run_bound a k j _ _ (mul_nonneg nl (guardNN n)) guardMax
  unfold pair plain
  exact (mul_le_mul_of_nonneg_left price (egNN k)).trans_eq (by unfold l; ring)

#print axioms overflow_le
end Uniform2754.ChainScalarProof
