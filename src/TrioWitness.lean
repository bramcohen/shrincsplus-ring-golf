import TrioPattern
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {q : ℕ} {W : Type} [Fintype W]
def occurs (r : Fin q → Pattern) (B : Fin q → Path) := ∏ j, hit (r j) (B j)
theorem hitNN (p : Pattern) (v : Path) : 0 ≤ hit p v := by unfold hit; split <;> norm_num
theorem independent (r : Fin q → Pattern) :
    umean (Fin q → Path) (occurs r) ≤ ∏ j, mass (r j) := by
  unfold occurs
  rw [Rank.product (fun j v => hit (r j) v)]
  exact prod_le_prod (fun _ _ => umean_nonneg (hitNN _)) (fun _ _ => one _)

-- A witness may impose additional conditions. Only coverage and the
-- prescribed hits matter. Any overlap between witnesses is harmless.
theorem witness (f : (Fin q → Path) → ℚ) (pattern : W → Fin q → Pattern) (cost : W → ℚ)
    (nn : ∀ w, 0 ≤ cost w)
    (cover : ∀ B, 0 < f B → ∃ w, f B ≤ cost w ∧ ∀ j, possible (pattern w j) (wire (B j))) :
    umean (Fin q → Path) f ≤ ∑ w, cost w * ∏ j, mass (pattern w j) := by
  have nonnegative (B : Fin q → Path) (w : W) : 0 ≤ cost w * occurs (pattern w) B :=
    mul_nonneg (nn _) (prod_nonneg fun _ _ => hitNN _ _)
  have h (B : Fin q → Path) : f B ≤ ∑ w, cost w * occurs (pattern w) B := by
    by_cases pos : 0 < f B
    · obtain ⟨w,price,marks⟩ := cover B pos
      apply le_trans _ (single_le_sum (fun u _ => nonnegative B u) (mem_univ w))
      have e : occurs (pattern w) B = 1 := prod_eq_one fun j _ => if_pos (marks j)
      rw [e,mul_one]
      exact price
    · exact (le_of_not_gt pos).trans (sum_nonneg fun u _ => nonnegative B u)
  apply (umean_mono h).trans
  rw [umean_sum]
  apply sum_le_sum
  intro w _
  rw [umean_mul_left]
  exact mul_le_mul_of_nonneg_left (independent _) (nn _)

theorem contact {i : Fin 31} {a b : ℕ}
    (pattern : Phys → W → Fin (load i) → Pattern) (cost : Phys → W → ℚ)
    (nn : ∀ x w, 0 ≤ cost x w)
    (cover : ∀ x B, 0 < dp i B x → ∃ w, dp i B x ≤ cost x w ∧
      ∀ j, possible (pattern x w j) (wire (B j)))
    (cap : ∀ x, (∑ w, cost x w * ∏ j, mass (pattern x w j)) ≤
      envelope (scaledOut a) (scaledOut b) x) : transfer i a b := by
  apply (remaining i).mpr
  intro x
  exact (witness (fun v => dp i v x) (pattern x) (cost x) (nn x) (cover x)).trans (cap x)
#print axioms witness
#print axioms contact
end
end Short2755.Primary.Trio.Joint
