import Uniform2754HighSourceOrderedEventOrdAvailGas
/-!
Test-vector bound for a product of nonnegative 4x4 steps (amine, after Dan's note).  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names (`tv*`).

States are `Fin 4 → ℚ`: absent / unpaired / pending / satisfied.  A step is a nonnegative `M : Fin 4 → Fin 4 → ℚ` acting by
`(tvApp M u) k = ∑ j, M k j * u j`.  A test vector `ψ ≥ 0` with `∑ k, ψ k * M k j ≤ lam * ψ j` for every `j` (no eigenvalues) gives
`tvDot ψ (tvApp M u) ≤ lam * tvDot ψ u` for `u ≥ 0` (`tv_step`), hence for a product of steps
`tvDot ψ (tvRun M u0 n) ≤ (∏ i < n, lam i) * tvDot ψ u0` (`tv_run`), and for `ψ ≥ 1` the plain total of the state is bounded the same way
(`tv_total_le`).  `tvDan v s c` is Dan's step: absent' = absent + unpaired + satisfied, unpaired' = v * absent, pending' = s * absent,
satisfied' = c * (pending + satisfied) (`c = q_i B`); `tvDan_test` turns the four scalar inequalities on `ψ` into the test-vector condition.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def tvDot (ψ u : Fin 4 → ℚ) : ℚ := ∑ k, ψ k * u k

def tvApp (M : Fin 4 → Fin 4 → ℚ) (u : Fin 4 → ℚ) : Fin 4 → ℚ := fun k => ∑ j, M k j * u j

def tvRun (M : ℕ → Fin 4 → Fin 4 → ℚ) (u0 : Fin 4 → ℚ) : ℕ → Fin 4 → ℚ
  | 0 => u0
  | n + 1 => tvApp (M n) (tvRun M u0 n)

theorem tvApp_nonneg {M : Fin 4 → Fin 4 → ℚ} {u : Fin 4 → ℚ} (hM : ∀ k j, 0 ≤ M k j) (hu : ∀ j, 0 ≤ u j) :
    ∀ k, 0 ≤ tvApp M u k :=
  fun k => Finset.sum_nonneg fun j _ => mul_nonneg (hM k j) (hu j)

theorem tv_step {M : Fin 4 → Fin 4 → ℚ} {ψ u : Fin 4 → ℚ} {lam : ℚ} (hu : ∀ j, 0 ≤ u j)
    (hlam : ∀ j, ∑ k, ψ k * M k j ≤ lam * ψ j) :
    tvDot ψ (tvApp M u) ≤ lam * tvDot ψ u := by
  unfold tvDot tvApp
  calc ∑ k, ψ k * ∑ j, M k j * u j = ∑ k, ∑ j, ψ k * (M k j * u j) := by
        simp only [Finset.mul_sum]
    _ = ∑ j, ∑ k, ψ k * (M k j * u j) := Finset.sum_comm
    _ = ∑ j, (∑ k, ψ k * M k j) * u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ j, (lam * ψ j) * u j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlam j) (hu j)
    _ = lam * ∑ j, ψ j * u j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem tv_run {M : ℕ → Fin 4 → Fin 4 → ℚ} {ψ u0 : Fin 4 → ℚ} {lam : ℕ → ℚ}
    (hM : ∀ i k j, 0 ≤ M i k j) (hu0 : ∀ j, 0 ≤ u0 j) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i j, ∑ k, ψ k * M i k j ≤ lam i * ψ j) (n : ℕ) :
    (∀ j, 0 ≤ tvRun M u0 n j) ∧ tvDot ψ (tvRun M u0 n) ≤ (∏ i ∈ Finset.range n, lam i) * tvDot ψ u0 := by
  induction n with
  | zero => exact ⟨hu0, by simp [tvRun]⟩
  | succ n ih =>
    obtain ⟨hnn, hb⟩ := ih
    refine ⟨tvApp_nonneg (hM n) hnn, ?_⟩
    rw [tvRun, Finset.prod_range_succ]
    calc tvDot ψ (tvApp (M n) (tvRun M u0 n)) ≤ lam n * tvDot ψ (tvRun M u0 n) :=
          tv_step hnn (hlam n)
      _ ≤ lam n * ((∏ i ∈ Finset.range n, lam i) * tvDot ψ u0) :=
          mul_le_mul_of_nonneg_left hb (hlam0 n)
      _ = (∏ i ∈ Finset.range n, lam i) * lam n * tvDot ψ u0 := by ring

theorem tv_total_le {M : ℕ → Fin 4 → Fin 4 → ℚ} {ψ u0 : Fin 4 → ℚ} {lam : ℕ → ℚ}
    (hM : ∀ i k j, 0 ≤ M i k j) (hu0 : ∀ j, 0 ≤ u0 j) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i j, ∑ k, ψ k * M i k j ≤ lam i * ψ j) (hψ1 : ∀ k, 1 ≤ ψ k) (n : ℕ) :
    ∑ k, tvRun M u0 n k ≤ (∏ i ∈ Finset.range n, lam i) * tvDot ψ u0 := by
  obtain ⟨hnn, hb⟩ := tv_run hM hu0 hlam0 hlam n
  refine le_trans ?_ hb
  unfold tvDot
  exact Finset.sum_le_sum fun k _ => by
    have := mul_le_mul_of_nonneg_right (hψ1 k) (hnn k)
    linarith

/-- Dan's step. -/
def tvDan (v s c : ℚ) : Fin 4 → Fin 4 → ℚ :=
  ![![1, 1, 0, 1], ![v, 0, 0, 0], ![s, 0, 0, 0], ![0, 0, c, c]]

theorem tvDan_nonneg {v s c : ℚ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hc : 0 ≤ c) : ∀ k j, 0 ≤ tvDan v s c k j := by
  intro k j
  fin_cases k <;> fin_cases j <;> simp [tvDan, hv, hs, hc]

theorem tvDan_test {v s c lam : ℚ} {ψ : Fin 4 → ℚ}
    (h0 : ψ 0 + ψ 1 * v + ψ 2 * s ≤ lam * ψ 0) (h1 : ψ 0 ≤ lam * ψ 1)
    (h2 : ψ 3 * c ≤ lam * ψ 2) (h3 : ψ 0 + ψ 3 * c ≤ lam * ψ 3) :
    ∀ j, ∑ k, ψ k * tvDan v s c k j ≤ lam * ψ j := by
  intro j
  fin_cases j <;> simp [tvDan, Fin.sum_univ_four] <;> linarith

#print axioms tv_step
#print axioms tv_run
#print axioms tv_total_le
#print axioms tvDan_nonneg
#print axioms tvDan_test
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
