import Uniform2754HighSourceOrderedEventOrdGasTV
/-!
Explicit test vector for Dan's 4-state step (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

* `tvVec c lam = (1, 1/lam, c/(lam (lam - c)), 1/(lam - c))`.
* `tvDan_explicit` : if `0 ≤ c < lam` and the characteristic inequality `1 + v/lam + s c/(lam (lam - c)) ≤ lam` holds, then `tvVec c lam` is a test vector
  for `tvDan v s c` with constant `lam` (no eigenvalues; `lam` may be any upper bound of the Perron root).
* `tv_step2`, `tv_run_var` : the chain with a different test vector at each date, `∑ k, φ k M k j ≤ lam ψ j` between consecutive vectors:
  `tvDot (ψ n) (tvRun M u0 n) ≤ (∏ lam) tvDot (ψ 0) u0`.
* `tv_total_le_pos` : the plain total from a positive lower bound `μ ≤ ψ k`.
* `tvDan_run_explicit` : `n` Dan steps with one `c` and one `lam`, bounded by `lam ^ n` times the vector-weighted start.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def tvVec (c lam : ℚ) : Fin 4 → ℚ := ![1, 1 / lam, c / (lam * (lam - c)), 1 / (lam - c)]

theorem tvDan_explicit {v s c lam : ℚ} (hc : 0 ≤ c) (hlc : c < lam)
    (hchar : 1 + v / lam + s * c / (lam * (lam - c)) ≤ lam) :
    ∀ j, ∑ k, tvVec c lam k * tvDan v s c k j ≤ lam * tvVec c lam j := by
  have hl : 0 < lam := lt_of_le_of_lt hc hlc
  have hlne : lam ≠ 0 := hl.ne'
  have hd : 0 < lam - c := sub_pos.mpr hlc
  have hdne : lam - c ≠ 0 := hd.ne'
  refine tvDan_test (v := v) (s := s) (c := c) (lam := lam) (ψ := tvVec c lam) ?_ ?_ ?_ ?_
  · have e1 : 1 / lam * v = v / lam := by ring
    have e2 : c / (lam * (lam - c)) * s = s * c / (lam * (lam - c)) := by ring
    simp only [tvVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [e1, e2]
    linarith
  · simp only [tvVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact le_of_eq (mul_one_div_cancel hlne).symm
  · simp only [tvVec, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.head_cons]
    exact le_of_eq (by field_simp)
  · simp only [tvVec, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    exact le_of_eq (by field_simp; ring)

theorem tv_step2 {M : Fin 4 → Fin 4 → ℚ} {φ ψ u : Fin 4 → ℚ} {lam : ℚ} (hu : ∀ j, 0 ≤ u j)
    (hlam : ∀ j, ∑ k, φ k * M k j ≤ lam * ψ j) :
    tvDot φ (tvApp M u) ≤ lam * tvDot ψ u := by
  unfold tvDot tvApp
  calc ∑ k, φ k * ∑ j, M k j * u j = ∑ k, ∑ j, φ k * (M k j * u j) := by
        simp only [Finset.mul_sum]
    _ = ∑ j, ∑ k, φ k * (M k j * u j) := Finset.sum_comm
    _ = ∑ j, (∑ k, φ k * M k j) * u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ j, (lam * ψ j) * u j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlam j) (hu j)
    _ = lam * ∑ j, ψ j * u j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem tv_run_var {M : ℕ → Fin 4 → Fin 4 → ℚ} {ψ : ℕ → Fin 4 → ℚ} {u0 : Fin 4 → ℚ} {lam : ℕ → ℚ}
    (hM : ∀ i k j, 0 ≤ M i k j) (hu0 : ∀ j, 0 ≤ u0 j) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i j, ∑ k, ψ (i + 1) k * M i k j ≤ lam i * ψ i j) (n : ℕ) :
    (∀ j, 0 ≤ tvRun M u0 n j) ∧
      tvDot (ψ n) (tvRun M u0 n) ≤ (∏ i ∈ Finset.range n, lam i) * tvDot (ψ 0) u0 := by
  induction n with
  | zero => exact ⟨hu0, by simp [tvRun]⟩
  | succ n ih =>
    obtain ⟨hnn, hb⟩ := ih
    refine ⟨tvApp_nonneg (hM n) hnn, ?_⟩
    rw [tvRun, Finset.prod_range_succ]
    calc tvDot (ψ (n + 1)) (tvApp (M n) (tvRun M u0 n)) ≤ lam n * tvDot (ψ n) (tvRun M u0 n) :=
          tv_step2 hnn (hlam n)
      _ ≤ lam n * ((∏ i ∈ Finset.range n, lam i) * tvDot (ψ 0) u0) :=
          mul_le_mul_of_nonneg_left hb (hlam0 n)
      _ = (∏ i ∈ Finset.range n, lam i) * lam n * tvDot (ψ 0) u0 := by ring

theorem tv_total_le_pos {ψ u : Fin 4 → ℚ} {μ : ℚ} (hμ : 0 < μ) (hψ : ∀ k, μ ≤ ψ k)
    (hu : ∀ j, 0 ≤ u j) : ∑ k, u k ≤ tvDot ψ u / μ := by
  rw [le_div_iff₀ hμ, Finset.sum_mul]
  unfold tvDot
  exact Finset.sum_le_sum fun k _ => by
    have := mul_le_mul_of_nonneg_right (hψ k) (hu k)
    linarith

theorem tvDan_run_explicit {v s : ℕ → ℚ} {c lam : ℚ} {u0 : Fin 4 → ℚ}
    (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, 0 ≤ s i) (hc : 0 ≤ c) (hlc : c < lam)
    (hchar : ∀ i, 1 + v i / lam + s i * c / (lam * (lam - c)) ≤ lam)
    (hu0 : ∀ j, 0 ≤ u0 j) (n : ℕ) :
    (∀ j, 0 ≤ tvRun (fun i => tvDan (v i) (s i) c) u0 n j) ∧
      tvDot (tvVec c lam) (tvRun (fun i => tvDan (v i) (s i) c) u0 n) ≤
        lam ^ n * tvDot (tvVec c lam) u0 := by
  have hl : 0 ≤ lam := (lt_of_le_of_lt hc hlc).le
  obtain ⟨h1, h2⟩ := tv_run (M := fun i => tvDan (v i) (s i) c) (ψ := tvVec c lam)
    (u0 := u0) (lam := fun _ => lam) (fun i => tvDan_nonneg (hv i) (hs i) hc) hu0 (fun _ => hl)
    (fun i => tvDan_explicit hc hlc (hchar i)) n
  refine ⟨h1, ?_⟩
  simpa using h2

#print axioms tvDan_explicit
#print axioms tv_run_var
#print axioms tv_total_le_pos
#print axioms tvDan_run_explicit
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
