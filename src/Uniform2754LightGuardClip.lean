import Uniform2754LightFoldSupport
import Uniform2754LightSparseEnough
import Uniform2754ChainWarmProofTraceStreamSparse

/-! UNTESTED. The dot product can read smaller l, so retain the whole square. -/
namespace WarmCore.Intake.Light.Stream
open Token

def squareGuard (s : Setup) (n : Nat) (W : Occupancy) :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => Sparse.guard s n W l i

theorem squareGuard_next (s : Setup) (n : Nat)
    (h : squareGuard s (n+1) (s.state (n+1)) = true) : s.test (n+1) = true := by
  change limits s (n+1) (s.state (n+1)) = true
  rw [Sparse.guard_eq]
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  have hlq := List.mem_range.mp hl
  have hiq := List.mem_range.mp hi
  by_cases inside : l ≤ 9 ∧ i ≤ 9
  · unfold squareGuard at h
    have row := List.all_eq_true.mp h l (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp row i (List.mem_range.mpr (by omega))
  unfold Sparse.guard
  simp only [Sparse.fold_eq, Sparse.dot_eq, Sparse.sample_eq]
  apply List.all_eq_true.mpr
  intro g _
  apply List.all_eq_true.mpr
  intro F _
  apply List.all_eq_true.mpr
  intro G _
  apply Bool.and_eq_true.mpr
  constructor
  · rw [foldAge_missing _ _ _ _ _ _ _ _ _ _ (s.missing_next n l i (by omega) g F G)]
    apply decide_eq_true
    unfold large
    exact Nat.pow_pos (by decide)
  · by_cases hl9 : 9 < l
    · simp only [decide_eq_true hl9, Bool.true_or]
    · apply Bool.or_eq_true.mpr
      right
      apply Flow.enough_sample (s.state (n+1)) s.q (Setup.age s.u (n+1)).1
        (Setup.age s.u (n+1)).2 (bounds (s.stage (n+1))) l i g F G
      intro k r H
      exact aged_missing _ _ _ _ _ _ _ _ _ (s.missing_next n k i (by omega) r F H)

#print axioms squareGuard_next
end WarmCore.Intake.Light.Stream
